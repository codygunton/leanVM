module

public import ProverAsm.Bus.X64.Table.Jobs.Ctl
import ProverAsm.Heavy

/-!
# A stretch of code with branches, as one check

`goesX` walks the code from a cut and checks every leaf: it is excluded by one of its conditions (`bad`), or it is at the cut `j`, writes only the phase's ranges, keeps the
registers but `ch`, and leaves the values `regs` and `mem`, the vector registers `vl'` with zeros above their four lanes, and the terms `T1` at their places. `PSt.toX`
turns it into a step of a proof. `vl` are the vector registers that the code reads, `vc` those that hold a constant, `tab` the terms at the start.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT eq_of_addT)
open ProverAsm.Bus.X64.Table.Fold

@[expose] public section

/-- The executor's state at a cut whose registers `vc` hold constants, by lanes. -/
def Ph.SC (p : Ph) (vc : List (RegMm × List Nat)) (vl : List RegMm) : SState := { p.S vl with vregs := vc.map (fun q ↦ (q.1, q.2.map .lit)) ++ (p.S vl).vregs }

def goesX (code : List Directive) (p : Ph) (vc : List (RegMm × List Nat)) (vl vl' : List RegMm) (cs : List Nat) (i j : Nat) (ch : List Reg64) (regs : List (Reg64 × Sym)) (mem : List (Loc × Sym)) (tab T1 : Tab)
    (bad : List (SBool × Bool)) : Bool :=
  match run code (jumpTable code) cs i (Ph.SC p vc vl) with
  | some lv => lv.all fun lf ↦ (match lf.stop with | .at _ => true | _ => false) && (lf.conds.any (fun c ↦ bad.any fun c' ↦ decide (c = c')) ||
      (decide (lf.stop = .at j) && writesWithin lf.S p.lim && sameRegs (p.S vl) lf.S ch && regs.all (fun q ↦ decide (lf.S.reg q.1 = some q.2)) &&
        mem.all (fun q ↦ decide (symAt lf.S q.1 = some q.2)) && vl'.all (fun r ↦ match lf.S.vreg r with | some ls => decide (ls.length ≤ 4) | none => false) &&
        T1.all fun e ↦ match (symAt lf.S e.1).bind (nfA fun g ↦ List.lookup g tab) with | some t => decide (addT t e.2 = []) | none => false))
  | none => false

end

public section

theorem vlookup_append {r : RegMm} {ls : List Sym} : ∀ {a b : List (RegMm × List Sym)}, vlookup r (a ++ b) = some ls → vlookup r a = some ls ∨ vlookup r b = some ls
  | [], _, h => .inr h
  | q :: a, b, h => by
    rw [List.cons_append, vlookup] at h
    rw [vlookup]
    split at h
    · rename_i hq
      rw [ite_eq_left hq]
      exact .inl h
    · rename_i hq
      rw [ite_eq_right hq]
      exact vlookup_append h

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {code : List Directive}

/-- **A stretch of code.** -/
theorem PSt.toX (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) {p : Ph} {bs : List (BitVec 64 × Nat)} (hr : Rgs x p bs) (h : Good x) {i : Nat}
    {vl vl' : List RegMm} {b : Nat → BitVec 64} {tab T1 : Tab} (s : PSt p bs k i st.data vl b tab st) {cs : List Nat} {j : Nat} {ch : List Reg64} {regs : List (Reg64 × Sym)} {mem : List (Loc × Sym)}
    {bad : List (SBool × Bool)} {vc : List (RegMm × List Nat)} (hvc : ∀ q ∈ vc, ∀ j < 8, lane64 (st.data.zmms.get512 q.1) j = BitVec.ofNat 64 (q.2.getD j 0)) (hc : goesX code p vc vl vl' cs i j ch regs mem tab T1 bad = true) (hbad : ∀ q ∈ bad, q.1.eval (p.env bs st.data) ≠ q.2) {L : List (Nat × Nat)}
    (hl : ∀ q ∈ p.lim, q.1 = 0 → q.2 ∈ L)
    {W : BitVec 64 → Prop} (hW : ∀ q ∈ p.lim, 0 < q.1 → ∀ a n, bs[q.1]? = some (a, n) → ∀ u, a.toNat + q.2.1 ≤ u.toNat → u.toNat < a.toNat + q.2.2 → W u) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + j)) ch L W st st' → (∀ q ∈ regs, reg st'.data q.1 = q.2.eval (p.env bs st.data)) →
      (∀ q ∈ mem, p.at bs st'.data q.1 = q.2.eval (p.env bs st.data)) → Hi st'.data vl' → (∀ e ∈ T1, p.at bs st'.data e.1 = den b e.2) → Eventually tr R st') : Eventually tr R st := by
  unfold goesX at hc
  split at hc
  · rename_i lv hw
    rw [List.all_eq_true] at hc
    have hm0 : Match (p.env bs st.data) (Ph.SC p vc vl) st.data := { s.m with
      vregs := fun r ls hl ↦ by
        have hl : vlookup r (vc.map (fun q ↦ (q.1, q.2.map .lit)) ++ (p.S vl).vregs) = some ls := hl
        rcases vlookup_append hl with hl | hl
        · obtain ⟨q, hq, he⟩ := List.mem_map.1 (vlookup_mem hl)
          cases he
          intro t ht
          simp only [AvxWidth.bits] at ht
          rw [hvc q hq t (by omega)]
          unfold vlaneAt
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases q.2[t]? <;> rfl
        · exact s.m.vregs r ls hl }
    have hin := hr.inB h
    refine walk_thenR (fun s P h ↦ .single (hlift s P h)) hpl hw s.wf (allOf_of_forall fun lf hlf ↦ ?_) (fun r a n hb j hj ↦ (hin r a n hb j hj).1) (fun r a n hb hr j hj ↦ (hin r a n hb j hj).2 hr) s.pc hm0
      (allOf_of_forall fun lf hlf st' ⟨hm, hcs, hpc⟩ ↦ ?_)
    · have := hc lf hlf
      rw [Bool.and_eq_true] at this
      cases hs : lf.stop <;> rw [hs] at this <;> first | trivial | (exact absurd this.1 Bool.false_ne_true)
    · have := hc lf hlf
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at this
      rcases this.2 with ⟨c, h1, c', h2, rfl⟩ | ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      · exact absurd (mem_of_allOf hcs h1) (hbad c h2)
      · rw [h1] at hpc
        rw [List.all_eq_true] at h4 h5 h6 h7
        have D := leaf_did hr h s hm h2 h3 hl hW
        rw [show st'.pc = _ from hpc] at D
        refine cont st' D (fun q hq ↦ hm.regs _ _ (of_decide_eq_true (h4 q hq))) (fun q hq ↦ s.sym_eq hm (of_decide_eq_true (h5 q hq))) (fun r hr' t h8 h9 ↦ ?_) fun e he ↦ ?_
        · have := h6 r hr'
          split at this
          · rename_i ls hls
            have hlen := of_decide_eq_true this
            rw [hm.vregs r ls hls t (by simp only [AvxWidth.bits]; omega)]
            unfold vlaneAt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            rfl
          · cases this
        · have := h7 e he
          split at this
          · rename_i t ht
            obtain ⟨u, h10, h11⟩ := Option.bind_eq_some_iff.1 ht
            rw [s.sym_eq hm h10, nfA_sound (fun g l hl ↦ s.tab _ (mem_lookup hl)) h11]
            exact eq_of_addT (of_decide_eq_true this)
          · cases this
  · cases hc

end

end ProverAsm.Bus.X64.Table
