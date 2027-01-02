module

public import ProverAsm.Bus.X64.Table.Small.GrpLoop
import Elf.X64.Sym.Cfg.Div

/-!
# A stretch that ends at a call

`PSt.walkR`: a run from a cut whose calls return to the directive `r`. What a leaf says is then about the environment `p.envR bs d k r`, which differs from the cut's in the
return address alone: `sym_eqR`, `tab_eqR`, `didR`.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den limb)
open ProverAsm.Bus.X64.Table.Fold

@[expose] public section

/-- The environment of a cut whose calls return to the directive `r`. -/
def _root_.ProverX64V3Clmul.Whir.Slots.Ph.envR [Host] (p : Ph) (bs : List (BitVec 64 × Nat)) (d : MachineData) (k r : Nat) : Env :=
  { p.env bs d with ret := (Host.addrOf (k + r)).toBitVec }

end

public section

variable [Host] {p : Ph} {bs : List (BitVec 64 × Nat)} {k i r : Nat} {m0 : MachineData} {vl : List RegMm} {b : Nat → BitVec 64} {tab : Tab}
  {st : MachineState} {Rd Wr : BitVec 64 → Prop} {tr : MachineState → (MachineState → Prop) → Prop} {code : List Directive}

theorem wfR {d : MachineData} (h : (p.env bs d).WFRo) : (p.envR bs d k r).WFRo := ⟨h.noWrap, h.mapped, h.disjointOf⟩

/-- **A run from a cut whose calls return to `r`.** -/
theorem _root_.ProverX64V3Clmul.Whir.Slots.PSt.walkR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) (hp : Placed code k) (hin : p.In Rd Wr bs) (h : PSt p bs k i m0 vl b tab st)
    (r : Nat) (hS : stFree none (p.S vl) = true) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts i (p.S vl) = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (p.envR bs st.data k r) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (p.envR bs st.data k r) k st' → Eventually tr R st') lv) : Eventually tr R st :=
  walk_thenR (env := p.envR bs st.data k r) hlift hp hw (wfR h.wf) hret (fun r a n hb j hj ↦ (hin r a n hb j hj).1) (fun r a n hb hr j hj ↦ (hin r a n hb j hj).2 hr) h.pc
    (Match.ret h.m hS) cont

theorem wf_next (hwf : (p.env bs st.data).WFRo) {S : SState} {d : MachineData} (hm : Match (p.envR bs st.data k r) S d) : (p.env bs d).WFRo :=
  ⟨hwf.noWrap, fun r a n hb j hj ↦ hm.kept_ro (wfR hwf) _ (hwf.mapped r a n hb j hj), hwf.disjointOf⟩

/-- **The executor's value of a place** is what the place holds. -/
theorem sym_eqR (hwf : (p.env bs st.data).WFRo) {S : SState} {d : MachineData} (hm : Match (p.envR bs st.data k r) S d) {l : Loc} {s : Sym}
    (hs : symAt S l = some s) : p.at bs d l = s.eval (p.envR bs st.data k r) := by
  cases l with
  | vr r j =>
    simp only [ProverX64V3Clmul.Whir.Slots.symAt] at hs
    split at hs
    · rename_i hj
      obtain ⟨ls, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact hm.vregs r ls h1 j (by simp only [AvxWidth.bits]; omega)
    · cases hs
  | mem r o =>
    simp only [ProverX64V3Clmul.Whir.Slots.symAt] at hs
    split at hs
    · rename_i n hn
      split at hs
      · rename_i hle
        cases hs
        obtain ⟨a, ha⟩ := hm.regions r n hn
        rw [Ph.at_mem (wf_next hwf hm) ha hle]
        have h1 := (hm.loadSym_ro (wfR hwf) ha hle (by omega)).1
        unfold word
        rw [h1]
        show BitVec.ofInt 64 ((BitVec.toNat _ : Nat) : Int) = _
        rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · cases hs
    · cases hs

/-- The table of the places `live` at a leaf. -/
theorem tab_eqR (h : PSt p bs k i m0 vl b tab st) {S : SState} {d : MachineData} (hm : Match (p.envR bs st.data k r) S d) :
    ∀ {live : List Loc} {tab' : Tab}, tabAt tab S live = some tab' → ∀ e ∈ tab', p.at bs d e.1 = den b e.2
  | [], _, ht, e, he => by cases ht; cases he
  | l :: ls, tab', ht, e, he => by
    unfold ProverX64V3Clmul.Whir.Slots.tabAt at ht
    split at ht
    · rename_i t h1
      obtain ⟨r, h2, rfl⟩ := Option.map_eq_some_iff.mp ht
      rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨s, h3, h4⟩ := Option.bind_eq_some_iff.mp h1
        rw [sym_eqR h.wf hm h3]
        exact nfA_sound (fun g l hl ↦ Eq.trans (by cases g <;> rfl) (h.tab _ (mem_lookup hl))) h4
      · exact tab_eqR h hm h2 e he
    · cases ht

/-- **What a leaf leaves.** -/
theorem didR {x : Cx} (hr : Rgs x p bs) (h : Good x) (s : PSt p bs k i st.data vl b tab st) (hS : stFree none (p.S vl) = true) {S : SState} {st' : MachineState}
    (hm : Match (p.envR bs st.data k r) S st'.data) (hw : writesWithin S p.lim = true) {ch : List Reg64} (hc : sameRegs (p.S vl) S ch = true) {L : List (Nat × Nat)}
    (hl : ∀ q ∈ p.lim, q.1 = 0 → q.2 ∈ L) {W : BitVec 64 → Prop}
    (hW : ∀ q ∈ p.lim, 0 < q.1 → ∀ a n, bs[q.1]? = some (a, n) → ∀ u, a.toNat + q.2.1 ≤ u.toNat → u.toNat < a.toNat + q.2.2 → W u) : Did x st'.pc ch L W st st' where
  pc := rfl
  regs r hn := by
    have h1 := List.all_eq_true.mp hc r (by cases r <;> simp [allRegs])
    rcases Bool.or_eq_true _ _ ▸ h1 with h1 | h1
    · obtain ⟨q, hq, he⟩ := List.any_eq_true.1 h1
      exact absurd (Reg64.eq_of_beq he ▸ hq) hn
    · split at h1
      · rename_i v v' h2 h3
        rw [hm.regs r _ h3, ← of_decide_eq_true h1]
        exact ((Match.ret s.m hS).regs r _ h2).symm
      · cases h1
  df := hm.df
  kept := hm.kept_ro (wfR s.wf)
  same := (hm.sameOutside_within (wfR s.wf) hw).mono fun a ⟨q, hq, c, n, hb, h2, h3⟩ ↦ by
    have hb : bs[q.1]? = some (c, n) := hb
    rcases Nat.eq_zero_or_pos q.1 with h0 | h0
    · rw [h0, hr.fr] at hb
      cases hb
      have h4 := h.room; have h5 := h.rsp
      have e : (rspOf x.m0 - BitVec.ofNat 64 x.fsz).toNat = (rspOf x.m0).toNat - x.fsz := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
      exact .inr ⟨q.2, hl q hq h0, by omega, by omega⟩
    · exact .inl (hW q hq h0 c n hb a h2 h3)

end

end ProverAsm.Bus.X64.Table.Small
