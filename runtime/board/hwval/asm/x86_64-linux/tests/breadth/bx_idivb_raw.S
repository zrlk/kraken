# Undefined flags: cf, pf, af, zf, sf, of
# idivb with the raw input registers: ax / cl, signed; a quotient outside
# -128..127 or cl = 0 is a divide error (#DE), a fault on both sides.

idivb %cl
