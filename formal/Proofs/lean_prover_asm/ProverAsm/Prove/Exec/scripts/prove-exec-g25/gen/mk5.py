h=open('g5head.lean').read().replace('JTLIST',open('g5jt.txt').read().strip())
cuts=open('g5cuts.lean').read()
walks=open('g5walks.lean').read()
edges=open('g5edges.lean').read() if __import__('os').path.exists('g5edges.lean') else ''
tail='''
/-- The cuts of G5's walks. -/
def cuts : List Nat :=
  [4868, 4873, 4875, 4935, 4959, 4983, 5035, 5057, 5069, 5077, 5078, 5258, 5090, 5099, 5107, 5125, 5176, 5198,
    5210, 5219, 5221, 5270, 5232, 5241, 5249, 5274, 5282]

/-! ## The walks -/

sym_walk w4854 := run code jt cuts c4854.i c4854.S
sym_walk w4868 := run code jt cuts c4868.i c4868.S
sym_walk w4873 := run code jt cuts c4873.i c4873.S
sym_walk w4875 := run code jt cuts c4875.i c4875.S
'''+walks+'''sym_walk w5274 := run code jt cuts c5274.i c5274.S
sym_walk w5282 := run code jt cuts c5282.i c5282.S
'''+edges+'''
end

end ProverAsm.Prove.Exec.G5
'''
open('/tmp/pg25/G5/Cuts.lean','w').write(h+cuts+tail)
