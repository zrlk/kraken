# Undefined flags: cf, pf, af, zf, sf, of
# divb with the raw input registers: ax / cl (al = quotient, ah = remainder);
# ah >= cl (or cl = 0) is a divide error (#DE), a fault on both sides.

divb %cl
