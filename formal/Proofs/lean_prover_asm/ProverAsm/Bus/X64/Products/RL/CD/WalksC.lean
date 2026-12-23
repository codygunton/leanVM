module

public import ProverAsm.Bus.X64.Products.RL.CD.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.CD.Step
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s vertical message, part c's walks

The walks from part c's cuts (`CD.Cuts`, `stopsCD`), from the entry `c0` to the groups' blocks of
the three trees, each checked by `walkR`: its `Plain` cuts, the cuts its calls return to (`free`,
returning to `fr<t>`, and `posix_memalign`, to `pm<t>`; `cdCallee`), a leaf at a panic's call
(`cdPanics`) with RSP the local area's base.
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wc0 := run code jumpTargets stopsCD c0.i c0.S

-- Part a's last walk (`eqA`), walked again here for its edge into `c0` (a leaf check stays in its
-- walk's module).
sym_walk wEqA := run code jumpTargets stopsA2 eqA.i eqA.S

/-- Tree 0's `leave_groups`, called from `eqA`'s walk and returning to `lgA 6359`: it writes the
state's 104 bytes at 1808 (`tb 0`), its argument (`LeaveGroupsPost`). -/
def lgCallee : Callee := { clim := [(8, 1808, 1912)] }

end

public section

theorem okc0 : walkR c0 [h721] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD c0.i c0.S) = true := by
  rw [wc0]; decide +kernel

theorem ckc0 : cOk c0 [h721] [] cdCallee (run code jumpTargets stopsCD c0.i c0.S) = true := by
  rw [wc0]; decide +kernel

/-- **Part a's last walk** (`eqA`): its leaf at `c0` an edge into it (`stackEdge`; the `hi` table's
ghosts copied from 672 to the `SplitEq`, `knownLoad`), its call tree 0's `leave_groups` returning to
`lgA 6359` (`lgCallee`). -/
theorem okEqA : walkR eqA [c0] [lgA 6359] (fun _ => lgCallee) [] []
    (run code jumpTargets stopsA2 eqA.i eqA.S) = true := by
  rw [wEqA]; decide +kernel

end

@[expose] public section

sym_walk wh721 := run code jumpTargets stopsCD h721.i h721.S

end

public section

theorem okh721 : walkR h721 [cf0, fr0, cf1, fr1, cf2, fr2, d0] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD h721.i h721.S) = true := by
  rw [wh721]; decide +kernel

theorem ckh721 : cOk h721 [cf0, fr0, cf1, fr1, cf2, fr2, d0] [] cdCallee (run code jumpTargets stopsCD h721.i h721.S) = true := by
  rw [wh721]; decide +kernel

end

@[expose] public section

sym_walk wcf0 := run code jumpTargets stopsCD cf0.i cf0.S

end

public section

theorem okcf0 : walkR cf0 [] [fr0] cdCallee [] cdPanics
    (run code jumpTargets stopsCD cf0.i cf0.S) = true := by
  rw [wcf0]; decide +kernel

theorem crcf0 : callR cf0 fr0 cdCallee [(.rdi, .var (1700 + 10 * doneIdx cf0.i + 8))]
    (run code jumpTargets stopsCD cf0.i cf0.S) = true := by
  rw [wcf0]; decide +kernel

theorem frcf0 : lbOk fr0 "free" (run code jumpTargets stopsCD cf0.i cf0.S) = true := by
  rw [wcf0]; decide +kernel

theorem ckcf0 : cOk cf0 [] [fr0] cdCallee (run code jumpTargets stopsCD cf0.i cf0.S) = true := by
  rw [wcf0]; decide +kernel

end

@[expose] public section

sym_walk wfr0 := run code jumpTargets stopsCD fr0.i fr0.S

end

public section

theorem okfr0 : walkR fr0 [cf1, fr1, cf2, fr2, d0] [pm0] cdCallee [] cdPanics
    (run code jumpTargets stopsCD fr0.i fr0.S) = true := by
  rw [wfr0]; decide +kernel

theorem ckfr0 : cOk fr0 [cf1, fr1, cf2, fr2, d0] [pm0] cdCallee (run code jumpTargets stopsCD fr0.i fr0.S) = true := by
  rw [wfr0]; decide +kernel

theorem crfr0 : callR fr0 pm0 cdCallee [(.rdi, .ptr 8 672), (.rsi, .lit 64)]
    (run code jumpTargets stopsCD fr0.i fr0.S) = true := by
  rw [wfr0]; decide +kernel

theorem lbfr0 : lbOk pm0 "posix_memalign" (run code jumpTargets stopsCD fr0.i fr0.S) = true := by
  rw [wfr0]; decide +kernel

end

@[expose] public section

sym_walk wpm0 := run code jumpTargets stopsCD pm0.i pm0.S

end

public section

theorem okpm0 : walkR pm0 [cf1, fr1, cf2, fr2, d0] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD pm0.i pm0.S) = true := by
  rw [wpm0]; decide +kernel

theorem ckpm0 : cOk pm0 [cf1, fr1, cf2, fr2, d0] [] cdCallee (run code jumpTargets stopsCD pm0.i pm0.S) = true := by
  rw [wpm0]; decide +kernel

end

@[expose] public section

sym_walk wcf1 := run code jumpTargets stopsCD cf1.i cf1.S

end

public section

theorem okcf1 : walkR cf1 [] [fr1] cdCallee [] cdPanics
    (run code jumpTargets stopsCD cf1.i cf1.S) = true := by
  rw [wcf1]; decide +kernel

theorem crcf1 : callR cf1 fr1 cdCallee [(.rdi, .var (1700 + 10 * doneIdx cf1.i + 8))]
    (run code jumpTargets stopsCD cf1.i cf1.S) = true := by
  rw [wcf1]; decide +kernel

theorem frcf1 : lbOk fr1 "free" (run code jumpTargets stopsCD cf1.i cf1.S) = true := by
  rw [wcf1]; decide +kernel

theorem ckcf1 : cOk cf1 [] [fr1] cdCallee (run code jumpTargets stopsCD cf1.i cf1.S) = true := by
  rw [wcf1]; decide +kernel

end

@[expose] public section

sym_walk wfr1 := run code jumpTargets stopsCD fr1.i fr1.S

end

public section

theorem okfr1 : walkR fr1 [cf2, fr2, d0] [pm1] cdCallee [] cdPanics
    (run code jumpTargets stopsCD fr1.i fr1.S) = true := by
  rw [wfr1]; decide +kernel

theorem ckfr1 : cOk fr1 [cf2, fr2, d0] [pm1] cdCallee (run code jumpTargets stopsCD fr1.i fr1.S) = true := by
  rw [wfr1]; decide +kernel

theorem crfr1 : callR fr1 pm1 cdCallee [(.rdi, .ptr 8 672), (.rsi, .lit 64)]
    (run code jumpTargets stopsCD fr1.i fr1.S) = true := by
  rw [wfr1]; decide +kernel

theorem lbfr1 : lbOk pm1 "posix_memalign" (run code jumpTargets stopsCD fr1.i fr1.S) = true := by
  rw [wfr1]; decide +kernel

end

@[expose] public section

sym_walk wpm1 := run code jumpTargets stopsCD pm1.i pm1.S

end

public section

theorem okpm1 : walkR pm1 [cf2, fr2, d0] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD pm1.i pm1.S) = true := by
  rw [wpm1]; decide +kernel

theorem ckpm1 : cOk pm1 [cf2, fr2, d0] [] cdCallee (run code jumpTargets stopsCD pm1.i pm1.S) = true := by
  rw [wpm1]; decide +kernel

end

@[expose] public section

sym_walk wcf2 := run code jumpTargets stopsCD cf2.i cf2.S

end

public section

theorem okcf2 : walkR cf2 [] [fr2] cdCallee [] cdPanics
    (run code jumpTargets stopsCD cf2.i cf2.S) = true := by
  rw [wcf2]; decide +kernel

theorem crcf2 : callR cf2 fr2 cdCallee [(.rdi, .var (1700 + 10 * doneIdx cf2.i + 8))]
    (run code jumpTargets stopsCD cf2.i cf2.S) = true := by
  rw [wcf2]; decide +kernel

theorem frcf2 : lbOk fr2 "free" (run code jumpTargets stopsCD cf2.i cf2.S) = true := by
  rw [wcf2]; decide +kernel

theorem ckcf2 : cOk cf2 [] [fr2] cdCallee (run code jumpTargets stopsCD cf2.i cf2.S) = true := by
  rw [wcf2]; decide +kernel

end

@[expose] public section

sym_walk wfr2 := run code jumpTargets stopsCD fr2.i fr2.S

end

public section

theorem okfr2 : walkR fr2 [d0] [pm2] cdCallee [] cdPanics
    (run code jumpTargets stopsCD fr2.i fr2.S) = true := by
  rw [wfr2]; decide +kernel

theorem ckfr2 : cOk fr2 [d0] [pm2] cdCallee (run code jumpTargets stopsCD fr2.i fr2.S) = true := by
  rw [wfr2]; decide +kernel

theorem crfr2 : callR fr2 pm2 cdCallee [(.rdi, .ptr 8 672), (.rsi, .lit 64)]
    (run code jumpTargets stopsCD fr2.i fr2.S) = true := by
  rw [wfr2]; decide +kernel

theorem lbfr2 : lbOk pm2 "posix_memalign" (run code jumpTargets stopsCD fr2.i fr2.S) = true := by
  rw [wfr2]; decide +kernel

end

@[expose] public section

sym_walk wpm2 := run code jumpTargets stopsCD pm2.i pm2.S

end

public section

theorem okpm2 : walkR pm2 [d0] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD pm2.i pm2.S) = true := by
  rw [wpm2]; decide +kernel

theorem ckpm2 : cOk pm2 [d0] [] cdCallee (run code jumpTargets stopsCD pm2.i pm2.S) = true := by
  rw [wpm2]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.CD
