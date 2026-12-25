"""Control: same search with the pair constraint OFF, restricted to small types, must rediscover known locally-Q graphs."""
import re
src=open('closure.py').read()
src=src.replace("def pair_ok(s,u,z):","def pair_ok(s,u,z):\n    return True\ndef _old(s,u,z):")
src=src.replace("if s.n>40: return","if s.n>14: return")
src=src.replace("types=[k for k in names]","types=[(4,0),(6,0),(6,1)]")
exec(compile(src,'control','exec'))
