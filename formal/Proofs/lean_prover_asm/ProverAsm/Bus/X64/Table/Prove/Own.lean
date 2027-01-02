module

public import ProverAsm.Bus.X64.Table.Prove.Step
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# Walks of the table sumcheck that write held blocks

`own_walk`: a walk whose leaves write the frame and the first bytes of one region, which is in the held blocks. What the cut keeps, the frame, and every other byte off the stack.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit
open ProverAsm.Contract.Bus.Rows (tableCode)

set_option Elab.async false

@[expose] public section

/-- **The leaf writes** the ranges `lim` of the frame, a callee's return address, and the first `w.2` bytes of region `w.1`. RSP is at offset `o` of region `0`, RBP as in the template. -/
def OwnLeaf (S : SState) (w : Nat × Nat) (o : Nat) (lim : List (Nat × Nat)) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 (o : Nat))) && (writesWithin S (((0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) ++ [(w.1, 0, w.2)]) && (lim.all (fun r ↦ Nat.ble (r.2 + 8) frameSize) && decide (S.reg .rbp = some (.var 18))))

end

public section

variable [Host] {c : TCall} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own rs : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A walk that writes held blocks.** -/
theorem own_walk (w : Nat × Nat) (hw0 : w.1 ≠ 0) (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own st.data) (hbp : reg st.data .rbp = rspOf c.m0 - 8#64) (hpl : Placed tableCode k)
    {vs : List (BitVec 64)} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run tableCode jt cuts A.i A.S = some lv) (hrs : A.regions (gh c vs) = frameReg c.m0 :: rs)
    (hr : AllOf (Seen c.S c.m0 st.data.dmem) rs) (hp : SepRo A.ro 1 rs) {V : BitVec 64 → Prop} (hW : ∀ b n, (A.regions (gh c vs))[w.1]? = some (b, n) → w.2 ≤ n ∧ ∀ q, InRange b n q → InRegions own q ∧ V q)
    (hpc : st.pc = Host.addrOf (k + A.i)) {rg : List (Reg64 × Sym)}
    (hA : A.regs = (.rsp, .ptr 0 8) :: (.rbp, .var 18) :: rg) (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k (gh c vs) st.data)) rg)
    (hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt k (gh c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k (gh c vs) st.data))) A.words)
    (hlab : AllOf (fun p : Label × Nat ↦ (A.envAt k (gh c vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt k (gh c vs) st.data) = (A.envAt k (gh c vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k (gh c vs) st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k (gh c vs) st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (gh c vs) st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', OwnLeaf lf.S w o lim = true ∧ o + f' = depth c.m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k (gh c vs) st.data) k st1 → Reaches s0 st1 →
      KeptC c f' σ' lines own st1.data → reg st1.data .rbp = reg st.data .rbp → FrSame c.m0 lim st.data.dmem st1.data.dmem → (∀ q, ¬ scratchRet c.m0 c.S q → ¬ V q → st1.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  have hr' : ∀ r ∈ rs, Seen c.S c.m0 st.data.dmem r := fun r hm ↦ mem_of_allOf hr hm
  refine tmpl_walk H h hpl hw hrs hr' hp hpc (fun p hm ↦ ?_) (fun w hm ↦ mem_of_allOf hwords hm) (fun p hm ↦ mem_of_allOf hlab hm) (fun p hm ↦ mem_of_allOf hal hm) hv hb hret hs (allOf_imp (fun lf hc st1 hl hs1 ↦ ?_) lv cont)
  · rw [hA] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (h.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hbp
    · exact mem_of_allOf hregs hm
  obtain ⟨o, lim, f', hok, hof, hc⟩ := hc
  simp only [OwnLeaf, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨ok1, ok2, ok3, ok5⟩ := hok
  have hfr : ∀ p ∈ (0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8), p.1 = 0 ∧ p.2.2 ≤ frameSize := fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨rfl, Nat.le_add_left _ _⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact ⟨rfl, Nat.le_of_ble_eq_true (List.all_eq_true.mp ok3 r hr)⟩
  obtain ⟨h1, h2, h3⟩ := tmpl_leaf H h hrs hr' hp hl ok1 hof ok2 (fun p hp ↦ (List.mem_append.mp hp).imp (hfr p) fun hp ↦ by
    rw [List.mem_singleton.mp hp]
    exact ⟨hw0, fun b n hb ↦ ⟨(hW b n hb).1, fun q hq ↦ .inr ((hW b n hb).2 q hq).1⟩⟩)
  refine hc st1 hl hs1 h1 ((tmpl_reg hl ok5).trans hbp.symm) (fun j hj hx ↦ h2 j hj fun r hm ↦ ?_) fun q hq hn ↦ h3 q hq fun p hp hne b n hb hx ↦ ?_
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hp, h0⟩ := List.mem_filter.mp hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr (Nat.zero_le _)
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
        simpa using hx r hr
    · rw [List.mem_singleton.mp hp] at h0
      exact absurd (beq_iff_eq.mp h0) hw0
  · rcases List.mem_append.mp hp with hp | hp
    · exact hne (hfr p hp).1
    rw [List.mem_singleton.mp hp] at hb hx
    obtain ⟨a1, a2⟩ := hW b n hb
    have hmem := List.mem_of_getElem? hb
    rw [hrs] at hmem
    have hnw : NoWrap b n := (List.mem_cons.mp hmem).elim (fun e ↦ (Prod.mk.inj e).1 ▸ (Prod.mk.inj e).2 ▸ frameReg_wrap H) fun hm ↦ (hr' _ hm).noWrap
    simp only at hx
    exact hn (a2 q ((inRange_iff hnw).mpr (by omega))).2

/-- **Such a step leaves** the blocks `bs` that it does not write. -/
theorem stay_own {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)} {V : BitVec 64 → Prop} {m m' : MachineData} (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own m) (hb : reg m' .rbp = reg m .rbp)
    (hf : FrSame c.m0 L m.dmem m'.dmem) (hs : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ V q → m'.dmem.get? q = m.dmem.get? q) (hV : ∀ q, V q → InRegions own q) (hbs : ∀ b ∈ bs, b ∈ own ∧ ∀ q, InRange b.1 b.2 q → ¬ V q) : Stay c L bs m m' :=
  ⟨hb, hf, fun b hm q hq ↦ hs q (h.own_stk H (hbs b hm).1 hq) ((hbs b hm).2 q hq), fun q hq ↦ hs q (fun hx ↦ H.stk_blocks hx (inl_reg hq)) fun hx ↦ let ⟨_, hb, hin⟩ := hV q hx; h.own_rw H hb hin hq⟩

end

#guard_axioms own_walk
#guard_axioms stay_own

end ProverAsm.Bus.X64.Table.Prove
