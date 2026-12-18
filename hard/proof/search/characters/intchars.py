from char2var import *
for n in sys.argv[1:]:
 try:go(n,'integer')
 except subprocess.TimeoutExpired:print(n,'timeout',flush=True)
