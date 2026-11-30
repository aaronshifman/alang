## #1 2026-11-25T00:00:00Z @7da063ca2d138cc48dcf7a75785cdddaf0ed55b422b41d360e117dee6e2c1ec2.0
`(json-pretty indent j)`: JSON.stringify's layout with indent spaces a level: one element or `"key": value` pair a line, `[]` and `{}` for empty containers, and no trailing newline. As in JSON.stringify, an indent above 10 is 10, and an indent of 0 or less is json-print. Errors as json-print's.
