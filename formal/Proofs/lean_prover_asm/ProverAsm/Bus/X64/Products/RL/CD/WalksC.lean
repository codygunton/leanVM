module

public import ProverAsm.Bus.X64.Products.RL.CD.Step
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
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

end

public section

theorem okc0 : walkR c0 [h721] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD c0.i c0.S) = true := by
  heavy_decide

theorem ckc0 : cOk c0 [h721] [] cdCallee (run code jumpTargets stopsCD c0.i c0.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wh721 := run code jumpTargets stopsCD h721.i h721.S

end

public section

theorem okh721 : walkR h721 [cf0, fr0, cf1, fr1, cf2, fr2, d0] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD h721.i h721.S) = true := by
  heavy_decide

theorem ckh721 : cOk h721 [cf0, fr0, cf1, fr1, cf2, fr2, d0] [] cdCallee (run code jumpTargets stopsCD h721.i h721.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wcf0 := run code jumpTargets stopsCD cf0.i cf0.S

end

public section

theorem okcf0 : walkR cf0 [] [fr0] cdCallee [] cdPanics
    (run code jumpTargets stopsCD cf0.i cf0.S) = true := by
  heavy_decide

theorem crcf0 : callR cf0 fr0 cdCallee [(.rdi, .var (1700 + 10 * doneIdx cf0.i + 8))]
    (run code jumpTargets stopsCD cf0.i cf0.S) = true := by
  heavy_decide

theorem frcf0 : lbOk fr0 "free" (run code jumpTargets stopsCD cf0.i cf0.S) = true := by
  heavy_decide

theorem ckcf0 : cOk cf0 [] [fr0] cdCallee (run code jumpTargets stopsCD cf0.i cf0.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wfr0 := run code jumpTargets stopsCD fr0.i fr0.S

end

public section

theorem okfr0 : walkR fr0 [cf1, fr1, cf2, fr2, d0] [pm0] cdCallee [] cdPanics
    (run code jumpTargets stopsCD fr0.i fr0.S) = true := by
  heavy_decide

theorem ckfr0 : cOk fr0 [cf1, fr1, cf2, fr2, d0] [pm0] cdCallee (run code jumpTargets stopsCD fr0.i fr0.S) = true := by
  heavy_decide

theorem crfr0 : callR fr0 pm0 cdCallee [(.rdi, .ptr 8 672), (.rsi, .lit 64)]
    (run code jumpTargets stopsCD fr0.i fr0.S) = true := by
  heavy_decide

theorem lbfr0 : lbOk pm0 "posix_memalign" (run code jumpTargets stopsCD fr0.i fr0.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wpm0 := run code jumpTargets stopsCD pm0.i pm0.S

end

public section

theorem okpm0 : walkR pm0 [cf1, fr1, cf2, fr2, d0] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD pm0.i pm0.S) = true := by
  heavy_decide

theorem ckpm0 : cOk pm0 [cf1, fr1, cf2, fr2, d0] [] cdCallee (run code jumpTargets stopsCD pm0.i pm0.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wcf1 := run code jumpTargets stopsCD cf1.i cf1.S

end

public section

theorem okcf1 : walkR cf1 [] [fr1] cdCallee [] cdPanics
    (run code jumpTargets stopsCD cf1.i cf1.S) = true := by
  heavy_decide

theorem crcf1 : callR cf1 fr1 cdCallee [(.rdi, .var (1700 + 10 * doneIdx cf1.i + 8))]
    (run code jumpTargets stopsCD cf1.i cf1.S) = true := by
  heavy_decide

theorem frcf1 : lbOk fr1 "free" (run code jumpTargets stopsCD cf1.i cf1.S) = true := by
  heavy_decide

theorem ckcf1 : cOk cf1 [] [fr1] cdCallee (run code jumpTargets stopsCD cf1.i cf1.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wfr1 := run code jumpTargets stopsCD fr1.i fr1.S

end

public section

theorem okfr1 : walkR fr1 [cf2, fr2, d0] [pm1] cdCallee [] cdPanics
    (run code jumpTargets stopsCD fr1.i fr1.S) = true := by
  heavy_decide

theorem ckfr1 : cOk fr1 [cf2, fr2, d0] [pm1] cdCallee (run code jumpTargets stopsCD fr1.i fr1.S) = true := by
  heavy_decide

theorem crfr1 : callR fr1 pm1 cdCallee [(.rdi, .ptr 8 672), (.rsi, .lit 64)]
    (run code jumpTargets stopsCD fr1.i fr1.S) = true := by
  heavy_decide

theorem lbfr1 : lbOk pm1 "posix_memalign" (run code jumpTargets stopsCD fr1.i fr1.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wpm1 := run code jumpTargets stopsCD pm1.i pm1.S

end

public section

theorem okpm1 : walkR pm1 [cf2, fr2, d0] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD pm1.i pm1.S) = true := by
  heavy_decide

theorem ckpm1 : cOk pm1 [cf2, fr2, d0] [] cdCallee (run code jumpTargets stopsCD pm1.i pm1.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wcf2 := run code jumpTargets stopsCD cf2.i cf2.S

end

public section

theorem okcf2 : walkR cf2 [] [fr2] cdCallee [] cdPanics
    (run code jumpTargets stopsCD cf2.i cf2.S) = true := by
  heavy_decide

theorem crcf2 : callR cf2 fr2 cdCallee [(.rdi, .var (1700 + 10 * doneIdx cf2.i + 8))]
    (run code jumpTargets stopsCD cf2.i cf2.S) = true := by
  heavy_decide

theorem frcf2 : lbOk fr2 "free" (run code jumpTargets stopsCD cf2.i cf2.S) = true := by
  heavy_decide

theorem ckcf2 : cOk cf2 [] [fr2] cdCallee (run code jumpTargets stopsCD cf2.i cf2.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wfr2 := run code jumpTargets stopsCD fr2.i fr2.S

end

public section

theorem okfr2 : walkR fr2 [d0] [pm2] cdCallee [] cdPanics
    (run code jumpTargets stopsCD fr2.i fr2.S) = true := by
  heavy_decide

theorem ckfr2 : cOk fr2 [d0] [pm2] cdCallee (run code jumpTargets stopsCD fr2.i fr2.S) = true := by
  heavy_decide

theorem crfr2 : callR fr2 pm2 cdCallee [(.rdi, .ptr 8 672), (.rsi, .lit 64)]
    (run code jumpTargets stopsCD fr2.i fr2.S) = true := by
  heavy_decide

theorem lbfr2 : lbOk pm2 "posix_memalign" (run code jumpTargets stopsCD fr2.i fr2.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wpm2 := run code jumpTargets stopsCD pm2.i pm2.S

end

public section

theorem okpm2 : walkR pm2 [d0] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD pm2.i pm2.S) = true := by
  heavy_decide

theorem ckpm2 : cOk pm2 [d0] [] cdCallee (run code jumpTargets stopsCD pm2.i pm2.S) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.RL.CD
