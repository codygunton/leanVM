module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Edge
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.RatCuts

/-!
# `segments::run`'s serial part (x86-64): `predict`'s ratio's reduction table

`AtP.tab`: at the ratio's block (798) the 16 bytes at `.LCPI485_0`, which the loop's templates do not hold, are `gf2_64::reduce`'s table.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)

public section

theorem rq0_S : (∀ p ∈ rqR, rq0.S.reg p.1 = some p.2) ∧ rq0.S.vreg .mm0 = some [.var 184, .var 185] := by decide +kernel

/-- `.LCPI485_0`'s bytes. -/
abbrev tabL : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

theorem tab_bytes : (∀ j (_ : j < 8), tabL[0 + j]? = some (Sym.byteOf (BitVec.ofNat 64 gSpillLo) j)) ∧
    ∀ j (_ : j < 8), tabL[8 + j]? = some (Sym.byteOf (BitVec.ofNat 64 gSpillHi) j) := by decide +kernel

/-- **The ratio's block's template with the table.** -/
theorem AtP.tab [Host] {c : Ctx} {X : PredX} {o : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64} {st : MachineState}
    (hpre : EntryPre c) (hL : Layout c) (h : AtP c X rq0 o a σ g st) : AtP c X rq o a σ g st := by
  have hA := h.held.at2
  have hb10 : (rq.envAt c.k g st.data).base 10 = addrOf Serial.lcpi0 :=
    Env.base_eq (n := 16) (show (rq.regions g)[10]? = _ by
      rw [Merge.regions_of h.held.baseG (rest := []) (List.append_nil _).symm]; rfl)
  have ht := ((h.held.core.pre hpre hL).runRo.1
    (Serial.lcpi0, tabL) List.mem_cons_self).1.1
  refine ⟨⟨?_, h.held.baseG, h.held.df, h.held.core⟩, h.loop⟩
  refine at2_of_base
    (base_of_at2 hA (rs := []) (al := []) (ro := []) (born := []) (vregs := [(.mm0, [.var 184, .var 185])]) (ret := 0) (labs := [])
      (bnds := []) (dty := []) rfl hL h.held.df h.held.core.sofar) hL h.held.baseG
    (sc_headSlots hA (rs := []) (al := []) (ro := []) (born := []) (vregs := [(.mm0, [.var 184, .var 185])]) (ret := 0) (labs := [])
      (bnds := []) (dty := []) rfl h.held.baseG) (C := rq) (rs := []) (al := []) (ro := []) (born := [])
    (vregs := [(.mm0, [.var 184, .var 185])]) (labs := []) (bnds := []) (dty := []) rfl (fun _ hr ↦ absurd hr List.not_mem_nil)
    (fun p hp ↦ hA.m.regs p.1 p.2 (rq0_S.1 p hp)) (fun w hw j hj ↦ ?_) (fun _ hr ↦ absurd hr List.not_mem_nil) (fun p hp ↦ ?_)
    (fun _ hr ↦ absurd hr List.not_mem_nil) (fun _ hr ↦ absurd hr List.not_mem_nil) (fun r b n hr hb ↦ ?_) trivial
  · rcases List.mem_append.mp hw with hw | hw
    · exact sc_known hA (List.mem_append_right _ hw) hj
    · simp only [lkW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only at hj ⊢ <;> rw [hb10]
      · refine (ht (0 + j) (by show 0 + j < 16; omega)).trans ?_
        exact (List.getElem?_eq_getElem _).symm.trans (tab_bytes.1 j hj)
      · refine (ht (8 + j) (by show 8 + j < 16; omega)).trans ?_
        exact (List.getElem?_eq_getElem _).symm.trans (tab_bytes.2 j hj)
  · rw [List.mem_singleton] at hp
    subst hp
    exact hA.m.vregs _ _ rq0_S.2
  · rw [Merge.regions_of (rest := []) h.held.baseG (List.append_nil _).symm, List.map_nil, List.append_nil,
      List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at hb
    cases hb

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
