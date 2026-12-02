//! What a paused value shows of its type (D1.5): `alang_types::Shape`, read from the heap
//! without running anything.

use alang_lower::Program;
use alang_store::Hash;
use alang_types::{Opacity, Shape};

use crate::heap::{Heap, Obj};
use crate::value::{Decoded, Word};

/// `w`'s shape, reading at most `left` more nodes (each read takes one; past them,
/// `Opaque(Cut)`).
pub(super) fn shape(h: &Heap, prog: &Program, w: Word, left: &mut usize) -> Shape<(Hash, u32)> {
    if *left == 0 {
        return Shape::Opaque(Opacity::Cut);
    }
    *left -= 1;
    match w.decode() {
        Decoded::Int(_) => Shape::Scalar("Int"),
        Decoded::Char(_) => Shape::Scalar("Char"),
        Decoded::Bool(_) => Shape::Scalar("Bool"),
        Decoded::Unit => Shape::Scalar("Unit"),
        Decoded::Ctor(id) => ctor(prog, id, Vec::new()),
        Decoded::Ptr(_) => match h.get(w) {
            Some(Obj::Ctor { tag, fields }) => {
                let fields = fields.iter().map(|f| shape(h, prog, *f, left)).collect();
                ctor(prog, *tag, fields)
            }
            Some(Obj::Str(_)) => Shape::Scalar("String"),
            Some(Obj::Bytes(_)) => Shape::Scalar("Bytes"),
            Some(Obj::Float(_)) => Shape::Scalar("Float"),
            Some(Obj::Scope(_)) => Shape::Scalar("Scope"),
            Some(Obj::Conn(_)) => Shape::Scalar("Conn"),
            Some(Obj::Listener(_)) => Shape::Scalar("Listener"),
            Some(Obj::TlsConn(_)) => Shape::Scalar("TlsConn"),
            Some(Obj::Array(xs)) => {
                // Elements past the budget are left out rather than cut: an array's elements
                // all have one type, so the first few show it.
                let mut out = Vec::new();
                for x in xs {
                    if *left == 0 {
                        break;
                    }
                    out.push(shape(h, prog, *x, left));
                }
                Shape::Holds("Array", out)
            }
            Some(Obj::Ref(x)) => Shape::Holds("Ref", vec![shape(h, prog, *x, left)]),
            Some(Obj::Mutex(x)) => Shape::Holds("Mutex", vec![shape(h, prog, *x, left)]),
            Some(Obj::Closure { .. } | Obj::Cont(_)) => Shape::Opaque(Opacity::Function),
            Some(Obj::Code(_) | Obj::Task { .. } | Obj::Chan(_)) => Shape::Opaque(Opacity::Object),
            None => Shape::Opaque(Opacity::Unknown),
        },
    }
}

/// Constructor `id`'s value: its data type, and its position among the type's constructors
/// (lowering numbers a type's constructors consecutively, in declaration order).
fn ctor(prog: &Program, id: u32, fields: Vec<Shape<(Hash, u32)>>) -> Shape<(Hash, u32)> {
    let Some(c) = prog.ctors.get(id as usize) else {
        return Shape::Opaque(Opacity::Unknown);
    };
    let index = prog.ctors[..id as usize]
        .iter()
        .rev()
        .take_while(|d| d.ty == c.ty)
        .count();
    Shape::Ctor {
        ty: c.ty,
        index,
        fields,
    }
}
