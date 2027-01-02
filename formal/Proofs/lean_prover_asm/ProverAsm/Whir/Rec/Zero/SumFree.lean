module

public import ProverAsm.Whir.Rec.Zero.SumLoop
import all ProverAsm.Whir.Rec.Zero.SumWalks
import ProverAsm.Whir.Rec.Zero.EntryArith
import ProverAsm.Whir.Rec.Zero.LoneLoop
import ProverAsm.Whir.Rec.Zero.TermsMem
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Rounds.State
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Commit.Part1
import ProverAsm.Whir.Open.Calls.Bytes
import ProverAsm.Runtime.X64.Hrk.Kit
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The rows of the projection and their output are freed (x86-64)

`rows_free`: from 598 to 615, the rows' blocks. `out_free`: from 615 to 621, the output's.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Open (itAt BdStay bd_of ck_walk Seen ghosts frameReg frame_slot own_live own_eq own_nodup addW got_seen got_at free_step)
open ProverAsm.Commit.X64.Keep (add_nat eq_nat ult_nat sub_nat)
open ProverAsm.Whir.Rec.Commit (nat64)
open ProverX64V3Clmul.Whir.Project
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The blocks of `u` rows from row `t` on. -/
def rowBlocks (pn : Nat → BitVec 64) (nT t u : Nat) : List (BitVec 64 × Nat) := (List.range' t u).map fun i ↦ (pn i, 24 * nT)

/-- **What the frees keep**, from the state `m1`: the blocks `rest`, the frame, and the saved registers RBX and R12. -/
structure FreedAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (bs rest : List (BitVec 64 × Nat)) (m1 m : MachineData) : Prop where
  ck : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' (bs ++ rest) m
  stay : BdStay m0 recFrame ps [] rest m1.dmem m.dmem
  rbx : reg m .rbx = reg m1 .rbx
  r12 : reg m .r12 = reg m1 .r12

end

public section

/-- A head that is once in the list is filtered out. -/
theorem filter_head {α : Type} [DecidableEq α] {b : α} {l : List α} (h : (b :: l).Nodup) : (b :: l).filter (· ≠ b) = l := by
  rw [List.filter_cons_of_neg (by simp), List.filter_eq_self]
  exact fun x hx ↦ decide_eq_true fun e ↦ (List.nodup_cons.mp h).1 (e ▸ hx)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 m1 : MachineData}
  {rest : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st : MachineState} {out : BitVec 64} {n nT N : Nat} {pn : Nat → BitVec 64} {rows : Nat → Array E} {R : MachineState → Prop}
  (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hpl : Placed recCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
include H hAr hpl hfree hSr

/-- **One `free`** of the head block. -/
theorem freed_call {b : BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)} {c : MachineState} (ck : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' ((b :: bs) ++ rest) c.data) (stay : BdStay m0 recFrame ps [] rest m1.dmem c.data.dmem)
    (rbx : reg c.data .rbx = reg m1 .rbx) (r12 : reg c.data .r12 = reg m1 .r12) (hpc : c.pc = Kraken.label! "free") (hdi : reg c.data .rdi = b.1)
    (cont : ∀ st' σ'', st'.pc = retOf c.data → FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ'' lines' bs rest m1 st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg c.data r) → Reaches c st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R c := by
  have hn := own_nodup ck
  have hf : ((b :: bs) ++ rest).filter (· ≠ b) = bs ++ rest := filter_head hn
  refine (eventually_reaches (free_step H hAr hfree hSr (by decide) (by decide) ck (b := b) (by simp) hpc hdi (R := fun st' ↦ st'.pc = retOf c.data ∧ (∃ σ'', FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ'' lines' bs rest m1 st'.data) ∧
    ∀ r, calleeSaved r = true → reg st'.data r = reg c.data r) fun st' σ'' h1 h2 h3 h4 h5 h6 ↦ ?_)).bind fun st' ⟨⟨h1, ⟨σ'', h2⟩, h3⟩, h4⟩ ↦ cont st' σ'' h1 h2 h3 h4
  rw [hf] at h2 h5
  exact .done _ ⟨h1, ⟨σ'', h2, stay.trans ⟨h4, h5.sub fun _ hb ↦ List.mem_append_right _ hb, h6⟩, (h3 .rbx rfl).trans rbx, (h3 .r12 rfl).trans r12⟩, h3⟩

/-- **The rows are freed**: from row `t` (608) to 615. -/
theorem rows_loop (hT : 0 < nT) (hnT : nT < 2 ^ 64) (hO : (out, 24 * n) ∈ rest) (hn : n < 2 ^ 32) (hR : ∀ t < n, RowAt m1.dmem (out + BitVec.ofNat 64 (24 * t)) (pn t) (rows t)) (hz : ∀ t, (rows t).size = nT)
    (cont : ∀ st' σ'', FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ'' lines' [] rest m1 st'.data → st'.pc = Host.addrOf (k + 615) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u t : Nat) (σ' : RtState) (c : MachineState), t + u + 1 = n → FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' (rowBlocks pn nT t (u + 1)) rest m1 c.data → reg c.data .r14 = out + BitVec.ofNat 64 (24 * t + 8) →
      reg c.data .r13 = BitVec.ofNat 64 (u + 1) → reg c.data .r15 = (Kraken.label! "free").toBitVec → c.pc = Host.addrOf (k + 608) → Reaches s0 c → Eventually (step1 Host.exe) R c := by
  have hS : recFrame + 8 ≤ S := by omega
  intro u
  induction u with
  | zero | succ u ih =>
    intro t σ' c ht h r14 r13 r15 hpc hr
    have hOm : ∀ l : List (BitVec 64 × Nat), (out, 24 * n) ∈ l ++ rest := fun _ ↦ List.mem_append_right _ hO
    have how : NoWrap out (24 * n) := (own_live h.ck (hOm _)).2.1
    have hv : ∀ q, InRange (out + BitVec.ofNat 64 (24 * t)) 24 q → InRange out (24 * n) q := fun q hq ↦ range_part (o := 24 * t) (by omega) hq
    obtain ⟨w0, w1, -, -⟩ := hR t (by omega)
    have keep : ∀ {o v : Nat}, o + 8 ≤ 24 → ProverAsm.Runtime.WordAt m1.dmem (out + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o) 8 v → ProverAsm.Runtime.WordAt c.data.dmem (out + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦
      hw.of_agree fun i hi ↦ h.stay.own _ hO _ (by rw [off_add, off_add]; exact inRange_lt' (by show _ < 24 * n; omega))
    let g := ghosts m0 recFrame [out + BitVec.ofNat 64 (24 * t), BitVec.ofNat 64 nT, pn t]
    have hcons : ∀ v, rowBlocks pn nT t (v + 1) = (pn t, 24 * nT) :: rowBlocks pn nT (t + 1) v := fun _ ↦ rfl
    refine ck_walk (rs := [(out + BitVec.ofNat 64 (24 * t), 24)]) (g := g) H hS hAr hpl h.ck (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wSn (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
      (fun r hr ↦ List.mem_singleton.mp hr ▸ (bd_of H hS (by decide) h.ck).seen H hAr (hOm _) (o := 24 * t) (n := 24) (by omega) (by decide)) (List.pairwise_singleton _ _) hpc ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil)
      ⟨trivial, rfl, trivial⟩ hr ⟨fun c2 hl _ _ ↦ ?_, fun c2 hl hr2 K ↦ ?_, trivial⟩
    · intro q hq
      simp only [atSn, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (show rspOf c.data = _ from h.ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr (A := atSn) (g := g) (k := k) (d := c.data) rfl 0).symm)
      exacts [r14.trans (off_add _ _ _).symm, r15]
    · intro w hw
      simp only [atSn, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 nT).toNat
        rw [nat64 hnT, ← hz t]
        exact keep (by decide) w0
      · exact keep (o := 8) (by decide) w1
    · exfalso
      have e : CmpOp.apply .eq .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 0) = true := hl.2.1.1
      rw [eq_nat hnT (by decide), decide_eq_true_eq] at e
      omega
    obtain ⟨a1, a2, -⟩ := K (o := 0) (f' := recFrame + 8) [(0, 0, 8)] rfl (by omega) (by decide +kernel) fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; exact ⟨rfl, by show 8 + 40 ≤ recFrame; decide⟩)
    rw [hcons] at a1
    refine freed_call H hAr hpl hfree hSr a1 (h.stay.trans (a2.weaken (fun b hb ↦ List.mem_filter.mpr ⟨List.mem_append_right _ hb, decide_eq_true List.not_mem_nil⟩) (by decide)) : BdStay m0 recFrame ps [] rest _ _) ((hl.1.regs .rbx (.reg .rbx) rfl).trans h.rbx)
      ((hl.1.regs .r12 (.reg .r12) rfl).trans h.r12) hl.2.2.1 (hl.1.regs .rdi (.var 20) rfl) fun c3 σ3 p3 h3 sv hr3 ↦ ?_
    have hr3 := hr2.trans hr3
    let g3 := ghosts m0 recFrame [out + BitVec.ofNat 64 (24 * t + 8), reg c3.data .r13]
    have r13c : reg c3.data .r13 = reg c.data .r13 := (sv .r13 rfl).trans (hl.1.regs .r13 (.reg .r13) rfl)
    have r14c : reg c3.data .r14 = out + BitVec.ofNat 64 (24 * t + 8) := (sv .r14 rfl).trans ((hl.1.regs .r14 (.ptr 1 8) rfl).trans (off_add _ _ _))
    have r15c : reg c3.data .r15 = (Kraken.label! "free").toBitVec := (sv .r15 rfl).trans (hl.1.regs .r15 _ rfl)
    have p3' : c3.pc = Host.addrOf (k + 614) := p3.trans hl.2.2.2
    have key : ∀ {l : List (BitVec 64 × Nat)}, FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ3 lines' l rest m1 c3.data → ∀ {lf : Leaf} {c4 : MachineState}, lf.Holds (atSo.envAt k g3 c3.data) k c4 → (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = recFrame + 8 → writesWithin lf.S lim = true →
          (∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨ (p.1 ≠ 0 ∧ ∀ b n, (atSo.regions g3)[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∃ b' ∈ ([] : List (BitVec 64 × Nat)), ∀ q, InRange b n q → InRange b'.1 b'.2 q)) →
          CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ3 lines' (l ++ rest) c4.data ∧ BdStay m0 recFrame ps (frOf lim) ((l ++ rest).filter (· ∉ ([] : List (BitVec 64 × Nat)))) c3.data.dmem c4.data.dmem ∧
            ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (atSo.regions g3)[p.1]? = some (b, n) → ¬ InRange b n q) → c4.data.dmem.get? q = c3.data.dmem.get? q) →
        (lf.S.reg .rsp = some (.ptr 0 8) ∧ writesWithin lf.S [] = true) → reg c4.data .rbx = reg c3.data .rbx → reg c4.data .r12 = reg c3.data .r12 →
        FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ3 lines' l rest m1 c4.data := fun {l} h3 {lf c4} _ K ⟨x1, x2⟩ e1 e2 ↦ by
      obtain ⟨b1, b2, -⟩ := K (o := 8) (f' := recFrame) [] x1 (by omega) x2 fun _ hq ↦ absurd hq List.not_mem_nil
      exact ⟨b1, h3.stay.trans (b2.weaken (fun b hb ↦ List.mem_filter.mpr ⟨List.mem_append_right _ hb, decide_eq_true List.not_mem_nil⟩) rfl), e1.trans h3.rbx, e2.trans h3.r12⟩
    refine ck_walk (rs := []) (g := g3) H hS hAr hpl h3.ck (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wSo (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl (fun _ hx ↦ absurd hx List.not_mem_nil)
      List.Pairwise.nil p3' ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr3 ⟨fun c4 hl4 hr4 K4 ↦ ?_, fun c4 hl4 hr4 K4 ↦ ?_, trivial⟩
    · intro q hq
      simp only [atSo, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact (show rspOf c3.data = _ from h3.ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr (A := atSo) (g := g3) (k := k) (d := c3.data) rfl 0).symm)
      exacts [r14c, rfl]
    · have e : CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg c3.data .r13) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true := hl4.2.1.1
      rw [r13c, r13, sub_nat (by omega) (by omega), eq_nat (by omega) (by decide), decide_eq_true_eq] at e
      have hk := key h3 hl4 K4 (by decide +kernel) (hl4.1.regs .rbx (.reg .rbx) rfl) (hl4.1.regs .r12 (.reg .r12) rfl)
      first
      | omega
      | exact cont c4 σ3 hk hl4.2.2 hr4
    · have e : CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg c3.data .r13) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false := hl4.2.1.1
      rw [r13c, r13, sub_nat (by omega) (by omega), eq_nat (by omega) (by decide), decide_eq_false_iff_not] at e
      have hk := key h3 hl4 K4 (by decide +kernel) (hl4.1.regs .rbx (.reg .rbx) rfl) (hl4.1.regs .r12 (.reg .r12) rfl)
      first
      | omega
      | refine ih (t + 1) σ3 c4 (by omega) hk ((hl4.1.regs .r14 (.bin .add .W64 (.lit 24) (.var 18)) rfl).trans ?_) ((hl4.1.regs .r13 (.bin .sub .W64 (.var 19) (.lit 1)) rfl).trans ?_) ((hl4.1.regs .r15 (.reg .r15) rfl).trans r15c) hl4.2.2 hr4
        · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (out + BitVec.ofNat 64 (24 * t + 8)) = _
          rw [addW, BitVec.add_comm, off_add, show 24 * t + 8 + 24 = 24 * (t + 1) + 8 by omega]
        · show BinOp.apply .sub .W64 (reg c3.data .r13) (BitVec.ofNat 64 1) = _
          rw [r13c, r13, sub_nat (by omega) (by omega)]; rfl

omit hpl hfree in
/-- The walks' facts, for a walk that writes its frame at most at the return address. -/
theorem freed_leaf {bs : List (BitVec 64 × Nat)} {c c' : MachineData} (h : FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' bs rest m1 c) {L : List (Nat × Nat)} (b1 : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' (bs ++ rest) c')
    (b2 : BdStay m0 recFrame ps L ((bs ++ rest).filter (· ∉ ([] : List (BitVec 64 × Nat)))) c.dmem c'.dmem) (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || ([] : List (Nat × Nat)).any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true)
    (e1 : reg c' .rbx = reg c .rbx) (e2 : reg c' .r12 = reg c .r12) : FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' bs rest m1 c' :=
  ⟨b1, h.stay.trans (b2.weaken (fun _ hb ↦ List.mem_filter.mpr ⟨List.mem_append_right _ hb, decide_eq_true List.not_mem_nil⟩) hL), e1.trans h.rbx, e2.trans h.r12⟩

/-- **The rows are freed**: from 598 to 615. -/
theorem rows_free (hG : ∀ i < 8, GotApart (off (off (rspOf m0) 8) i) 1) (hT : 0 < nT) (hnT : nT < 2 ^ 64) (hO : (out, 24 * n) ∈ rest) (h0 : 0 < n) (hn : n < 2 ^ 32) (hR : ∀ t < n, RowAt m1.dmem (out + BitVec.ofNat 64 (24 * t)) (pn t) (rows t)) (hz : ∀ t, (rows t).size = nT)
    (h : FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' (rowBlocks pn nT 0 n) rest m1 st.data) (w224 : FrWord m0 224 out.toNat st.data) (r13 : reg st.data .r13 = BitVec.ofNat 64 n) (hpc : st.pc = Host.addrOf (k + 598)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ'' lines' [] rest m1 st'.data → st'.pc = Host.addrOf (k + 615) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have hsym : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  let g := ghosts m0 recFrame [gotAddr "free", out]
  refine ck_walk (rs := [(gotAddr "free", 8)]) (g := g) H hS hAr hpl h.ck (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wSm (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
    (fun r hr ↦ List.mem_singleton.mp hr ▸ got_seen H hG h.ck hsym) (List.pairwise_singleton _ _) hpc ?_ ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil)
    ⟨trivial, trivial⟩ hr ⟨fun c hl hr2 K ↦ ?_, trivial⟩
  · intro q hq
    rw [List.mem_singleton.mp hq]
    exact (show rspOf st.data = _ from h.ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr (A := atSm) (g := g) (k := k) (d := st.data) rfl 0).symm)
  · intro w hw
    simp only [atSm, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ProverAsm.Whir.Open.fr_word (n := 8) w224
    · show ProverAsm.Runtime.WordAt _ (gotAddr "free" + BitVec.ofNat 64 0) 8 _
      rw [show gotAddr "free" + BitVec.ofNat 64 0 = gotAddr "free" from BitVec.add_zero _]
      exact ((got_at h.ck).1 _ hsym).1
  · intro q hq
    rw [List.mem_singleton.mp hq]
    rfl
  obtain ⟨b1, b2, -⟩ := K (o := 8) (f' := recFrame) [] rfl (by omega) (by decide +kernel) fun _ hq ↦ absurd hq List.not_mem_nil
  have hk := freed_leaf (Sr := Sr) H hAr hSr h b1 b2 rfl (hl.1.regs .rbx (.reg .rbx) rfl) (hl.1.regs .r12 (.reg .r12) rfl)
  obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
  refine rows_loop H hAr hpl hfree hSr hT hnT hO hn hR hz cont u 0 σ' c (by omega) hk ((hl.1.regs .r14 (.bin .add .W64 (.var 19) (.lit 8)) rfl).trans ?_) ((hl.1.regs .r13 (.reg .r13) rfl).trans r13) (hl.1.regs .r15 (.label "free") rfl) hl.2.2 hr2
  show BinOp.apply .add .W64 out (BitVec.ofNat 64 8) = _
  rw [addW]

/-- **The rows' output is freed**: from 615 to 621. -/
theorem out_free (hG : ∀ i < 8, GotApart (off (off (rspOf m0) 8) i) 1) (h0 : 0 < n) (hn : n < 2 ^ 32) (h : FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' [] ((out, 24 * n) :: rest) m1 st.data) (w40 : FrWord m0 40 n st.data) (w224 : FrWord m0 224 out.toNat st.data)
    (hpc : st.pc = Host.addrOf (k + 615)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ'' lines' [] rest m1 st'.data → st'.pc = Host.addrOf (k + 621) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS : recFrame + 8 ≤ S := by omega
  have hsym : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have h1 : FreedAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' [(out, 24 * n)] rest m1 st.data := ⟨h.ck, h.stay.weaken (fun _ hb ↦ List.mem_cons_of_mem _ hb) rfl, h.rbx, h.r12⟩
  let g := ghosts m0 recFrame [gotAddr "free", BitVec.ofNat 64 n, out]
  refine ck_walk (rs := [(gotAddr "free", 8)]) (g := g) H hS hAr hpl h1.ck (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wSp (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl
    (fun r hr ↦ List.mem_singleton.mp hr ▸ got_seen H hG h.ck hsym) (List.pairwise_singleton _ _) hpc ?_ ?_ ?_ (fun _ hx ↦ absurd hx List.not_mem_nil)
    ⟨trivial, rfl, trivial⟩ hr ⟨fun c hl _ _ ↦ ?_, fun c hl hr2 K ↦ ?_, trivial⟩
  · intro q hq
    rw [List.mem_singleton.mp hq]
    exact (show rspOf st.data = _ from h.ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr (A := atSp) (g := g) (k := k) (d := st.data) rfl 0).symm)
  · intro w hw
    simp only [atSp, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 n).toNat
      rw [nat64 (by omega)]
      exact ProverAsm.Whir.Open.fr_word (n := 8) w40
    · exact ProverAsm.Whir.Open.fr_word (n := 8) w224
    · show ProverAsm.Runtime.WordAt _ (gotAddr "free" + BitVec.ofNat 64 0) 8 _
      rw [show gotAddr "free" + BitVec.ofNat 64 0 = gotAddr "free" from BitVec.add_zero _]
      exact ((got_at h.ck).1 _ hsym).1
  · intro q hq
    rw [List.mem_singleton.mp hq]
    rfl
  · exfalso
    have e : CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [eq_nat (by omega) (by decide), decide_eq_true_eq] at e
    omega
  obtain ⟨b1, b2, -⟩ := K (o := 0) (f' := recFrame + 8) [(0, 0, 8)] rfl (by omega) (by decide +kernel) fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; exact ⟨rfl, by show 8 + 40 ≤ recFrame; decide⟩)
  exact freed_call (bs := []) H hAr hpl hfree hSr b1 (h1.stay.trans (b2.weaken (fun b hb ↦ List.mem_filter.mpr ⟨List.mem_append_right _ hb, decide_eq_true List.not_mem_nil⟩) (by decide)) : BdStay m0 recFrame ps [] rest _ _)
    ((hl.1.regs .rbx (.reg .rbx) rfl).trans h.rbx) ((hl.1.regs .r12 (.reg .r12) rfl).trans h.r12) hl.2.2.1 (hl.1.regs .rdi (.var 20) rfl) fun c3 σ3 p3 h3 _ hr3 ↦ cont c3 σ3 h3 (p3.trans hl.2.2.2) (hr2.trans hr3)

end

end

#guard_axioms rows_free
#guard_axioms out_free

end ProverAsm.Whir.Rec.Zero
