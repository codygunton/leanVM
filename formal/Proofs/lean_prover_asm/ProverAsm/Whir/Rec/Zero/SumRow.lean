module

public import ProverAsm.Whir.Rec.Zero.SumAdd
import all ProverAsm.Whir.Rec.Zero.SumWalks
import ProverAsm.Whir.Rec.Zero.EntryArith
import ProverAsm.Whir.Rec.Zero.LoneLoop
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Commit.Part1
import ProverAsm.Whir.Open.Calls.Bytes
import ProverAsm.Runtime.X64.Hrk.Kit
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Keccak.X64.HashMany.RemExit
import ProverAsm.Heavy

/-!
# One row of the projection is added to its lane: from the lane's number to the row's end (x86-64)

`add_row`: from 516 or 521, where RAX is the lane `q`, to 498: the row's elements are added to `P` from place `q * nT` on. No panic of the bounds (7579, 7582) can happen.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Open (itAt BdStay bd_of ck_walk Seen ghosts frameReg frame_slot own_live own_eq own_nodup addW)
open ProverAsm.Commit.X64.Keep (add_nat eq_nat ult_nat sub_nat)
open ProverAsm.Whir.Rec.Commit (nat64)
open ProverX64V3Clmul.Whir.Project ProverX64V3Clmul.Whir.Project.Walk
open LeanVM.Parameters

set_option linter.unusedSectionVars false

public section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 : MachineData}
  {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st : MachineState} {p r : BitVec 64} {N nT s : Nat} {f x : Nat → E} {R : MachineState → Prop}

/-- The registers that `AddAt` keeps, one by one. -/
theorem keep_regs {m m' : MachineData} (h1 : reg m' .rbx = reg m .rbx) (h2 : reg m' .r8 = reg m .r8) (h3 : reg m' .r10 = reg m .r10) (h4 : reg m' .rbp = reg m .rbp) (h5 : reg m' .r13 = reg m .r13) :
    ∀ r ∈ [Reg64.rbx, .r8, .r10, .rbp, .r13], reg m' r = reg m r := fun r hr ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h3, h4, h5]

/-- **A walk that writes nothing**: all facts of `AddAt` are kept. -/
theorem add_idle {m1 : MachineData} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hpl : Placed recCode k) (hp : (p, 24 * N) ∈ own)
    (h : AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 f st.data) {A : Cut2} {g : Nat → BitVec 64} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts A.i A.S = some lv)
    {rs : List (BitVec 64 × Nat)} (hA : A.regions g = frameReg m0 recFrame 8 :: rs) (hs : ∀ r ∈ rs, Seen S m0 8 st.data.dmem r) (ha : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hv : A.vregs = []) (hbd : A.bounds = []) (hlb : A.labels = [])
    (hals : A.aliases = []) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ q ∈ A.regs, reg st.data q.1 = q.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)).toNat)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st)
    (hlf : ∀ lf ∈ lv, lf.S.reg .rsp = some (.ptr 0 8) ∧ writesWithin lf.S [] = true)
    (next : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → ((∀ r ∈ [Reg64.rbx, .r8, .r10, .rbp, .r13], reg st'.data r = reg st.data r) → AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 f st'.data) →
      Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  refine ck_walk (rs := rs) (g := g) H hS hAr hpl h.ck (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) hw (by rw [hv]; exact fun _ hx ↦ absurd hx List.not_mem_nil) (by rw [hbd]; exact fun _ hx ↦ absurd hx List.not_mem_nil) hA hs ha
    hpc hregs hwords (by rw [hlb]; exact fun _ hx ↦ absurd hx List.not_mem_nil) (by rw [hals]; exact fun _ hx ↦ absurd hx List.not_mem_nil) hret hr (allOf_of_forall fun lf hm st' hl hr' K ↦ mem_of_allOf next hm st' hl hr' fun hk ↦ ?_)
  obtain ⟨x1, x2⟩ := hlf lf hm
  obtain ⟨c1, c2, c3⟩ := K (o := 8) (f' := recFrame) [] x1 (by omega) x2 fun _ hq ↦ absurd hq List.not_mem_nil
  refine ⟨c1, h.stay.trans (c2.weaken (fun b hb ↦ ?_) rfl), h.els.same fun _ hi ↦ c3 _ (h.ck.own_stk H hp (inRange_lt' hi)) fun _ hq ↦ absurd hq List.not_mem_nil, fun r h9 ↦ (hk r h9).trans (h.regs r h9)⟩
  exact List.mem_filter.mpr ⟨(List.mem_filter.mp hb).1, decide_eq_true List.not_mem_nil⟩

/-- **A row's elements are added** from element `j` on, from the single turns' start (552, where `j` is 0, or 553). -/
theorem add_rest {m1 : MachineData} (V : AddEnv S rt σ T pool wp tb cell sc blocks ps m0 own p N r nT s x m1 k) (hN : N < 2 ^ 60) {R12 : BitVec 64}
    (cont : ∀ st', AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 (addTo f s nT x) st'.data → reg st'.data .r12 = R12 → st'.pc = Host.addrOf (k + 498) → Reaches s0 st' → Eventually (step1 Host.exe) R st') {j : Nat}
    (hj : j < nT) (h : AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 (addTo f s j x) st.data) (rax : st.pc = Host.addrOf (k + 552) ∧ j = 0 ∨ st.pc = Host.addrOf (k + 553) ∧ reg st.data .rax = BitVec.ofNat 64 j)
    (rdi : reg st.data .rdi = p + BitVec.ofNat 64 (24 * s)) (r11 : reg st.data .r11 = r) (rdx : reg st.data .rdx = BitVec.ofNat 64 nT) (r12 : reg st.data .r12 = R12) (hr : Reaches s0 st) : Eventually (step1 Host.exe) R st := by
  have hF := V.fits
  obtain ⟨t, ht⟩ : ∃ t, j + t + 1 = nT := ⟨nT - j - 1, by omega⟩
  let g := ghosts m0 recFrame [reg st.data .rax, r, BitVec.ofNat 64 nT]
  have sp : rspOf st.data = (Sym.ptr 0 8).eval ((atSi 552).envAt k g st.data) := (show rspOf st.data = _ from h.ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr (A := atSi 552) (g := g) (k := k) (d := st.data) rfl 0).symm)
  have go : ∀ c : MachineState, AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 (addTo f s j x) c.data → reg c.data .rax = BitVec.ofNat 64 j → reg c.data .rdi = reg st.data .rdi → reg c.data .rsi = r + BitVec.ofNat 64 (24 * j + 16) →
      reg c.data .rdx = BitVec.ofNat 64 (t + 1) → reg c.data .r12 = reg st.data .r12 → c.pc = Host.addrOf (k + 559) → Reaches s0 c → Eventually (step1 Host.exe) R c := fun c h1 h2 h3 h4 h5 h6 h7 h8 ↦
    one_loop (st := c) V hN (fun st' a1 a2 a3 a4 ↦ cont st' a1 (a2.trans (h6.trans r12)) a3 a4) t j c ht h1 h2 (h3.trans rdi) h4 h5 rfl h7 h8
  rcases rax with ⟨hpc, rfl⟩ | ⟨hpc, rax⟩
  · refine add_idle V.home V.args V.room V.placed V.inP h (A := atSi 552) (g := g) (rs := []) wSi rfl (fun _ hx ↦ absurd hx List.not_mem_nil) List.Pairwise.nil rfl rfl rfl rfl hpc ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨trivial, trivial⟩ hr (by decide +kernel)
      ⟨fun st' hl hr' K ↦ go st' (K (keep_regs (hl.1.regs .rbx (.reg .rbx) rfl) (hl.1.regs .r8 (.reg .r8) rfl) (hl.1.regs .r10 (.reg .r10) rfl) (hl.1.regs .rbp (.reg .rbp) rfl) (hl.1.regs .r13 (.reg .r13) rfl))) ((hl.1.regs .rax _ rfl).trans rfl) ((hl.1.regs .rdi _ rfl).trans rfl) ((hl.1.regs .rsi _ rfl).trans ?_) ((hl.1.regs .rdx _ rfl).trans ?_) ((hl.1.regs .r12 _ rfl).trans rfl) hl.2.2 hr', trivial⟩
    · intro q hq
      simp only [atSi, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [sp, rfl, r11, rdx]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) r = _
      rw [addW, BitVec.add_comm]
    · show BitVec.ofNat 64 nT = _
      rw [← ht, Nat.zero_add]
  · refine add_idle V.home V.args V.room V.placed V.inP h (A := atSi 553) (g := g) (rs := []) wSj rfl (fun _ hx ↦ absurd hx List.not_mem_nil) List.Pairwise.nil rfl rfl rfl rfl hpc ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨trivial, trivial⟩ hr (by decide +kernel)
      ⟨fun st' hl hr' K ↦ go st' (K (keep_regs (hl.1.regs .rbx (.reg .rbx) rfl) (hl.1.regs .r8 (.reg .r8) rfl) (hl.1.regs .r10 (.reg .r10) rfl) (hl.1.regs .rbp (.reg .rbp) rfl) (hl.1.regs .r13 (.reg .r13) rfl))) ((hl.1.regs .rax _ rfl).trans rax) ((hl.1.regs .rdi _ rfl).trans rfl) ((hl.1.regs .rsi _ rfl).trans ?_) ((hl.1.regs .rdx _ rfl).trans ?_) ((hl.1.regs .r12 _ rfl).trans rfl) hl.2.2 hr', trivial⟩
    · intro q hq
      simp only [atSi, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [sp, rfl, r11, rdx]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 r (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st.data .rax) (BinOp.apply .mul .W64 (reg st.data .rax) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))) = _
      rw [rax, el24_val, addW, BitVec.add_comm, off_add]
    · show BinOp.apply .sub .W64 (BitVec.ofNat 64 nT) (reg st.data .rax) = _
      rw [rax, sub_nat (by omega) (by omega), show nT - j = t + 1 by omega]

/-- **The row's elements are added by the vector turns** and the rest by the single ones, from 571. -/
theorem add_vec {m1 : MachineData} (V : AddEnv S rt σ T pool wp tb cell sc blocks ps m0 own p N r nT s x m1 k) (hN : N < 2 ^ 60) (h4 : 4 ≤ nT)
    (cont : ∀ st', AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 (addTo f s nT x) st'.data → reg st'.data .r12 = reg st.data .r12 → st'.pc = Host.addrOf (k + 498) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (h : AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 f st.data) (rdi : reg st.data .rdi = p + BitVec.ofNat 64 (24 * s)) (r11 : reg st.data .r11 = r) (rdx : reg st.data .rdx = BitVec.ofNat 64 nT)
    (hpc : st.pc = Host.addrOf (k + 571)) (hr : Reaches s0 st) : Eventually (step1 Host.exe) R st := by
  have hF := V.fits
  obtain ⟨u, hu⟩ : ∃ u, 4 * (u + 1) = nT - nT % 4 := ⟨nT / 4 - 1, by omega⟩
  have hm : BinOp.apply .and .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 18446744073709551612) = BitVec.ofNat 64 (4 * (u + 1)) := by
    rw [show BinOp.apply .and .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 18446744073709551612) = BitVec.ofNat 64 nT &&& BitVec.ofNat 64 18446744073709551612 from BitVec.setWidth_eq _]
    refine BitVec.eq_of_toNat_eq ?_
    rw [ProverAsm.Keccak.X64.HashMany.and_m4, nat64 (by omega), nat64 (by omega), hu]
  let g := ghosts m0 recFrame [BitVec.ofNat 64 nT, r, reg st.data .r12]
  refine add_idle V.home V.args V.room V.placed V.inP h (A := atSg) (g := g) (rs := []) wSg rfl (fun _ hx ↦ absurd hx List.not_mem_nil) List.Pairwise.nil rfl rfl rfl rfl hpc ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨trivial, trivial⟩ hr (by decide +kernel)
    ⟨fun c hl hr' K ↦ ?_, trivial⟩
  · intro q hq
    simp only [atSg, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (show rspOf st.data = _ from h.ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr (A := atSg) (g := g) (k := k) (d := st.data) rfl 0).symm)
    exacts [rdx, r11, rfl]
  have r9 : reg c.data .r9 = reg st.data .r12 := (hl.1.regs .r9 _ rfl).trans rfl
  refine vec_loop (st := c) (f := f) (σ' := σ') (lines' := lines') (own := own) V hN (fun st' j a1 a2 a3 a4 ↦ ?_) (M := 4 * (u + 1)) (by omega) u 0 c (by omega) ?_ ((hl.1.regs .r15 _ rfl).trans rfl) (((hl.1.regs .rdi _ rfl).trans rfl).trans rdi) (((hl.1.regs .rsi _ rfl).trans rfl).trans (BitVec.add_zero _).symm)
    ((hl.1.regs .r14 _ rfl).trans hm) ((hl.1.regs .rax _ rfl).trans hm) ((hl.1.regs .rdx _ rfl).trans rfl) ((hl.1.regs .r11 _ rfl).trans rfl) rfl hl.2.2 hr'
  · rcases a3 with ⟨rfl, b1⟩ | ⟨hj, b1, b2, b3, b4, b5⟩
    · exact cont st' a1 (a2.trans r9) b1 a4
    · exact add_rest V hN cont hj a1 (.inr ⟨b1, b2⟩) b3 b4 b5 (a2.trans r9) a4
  · rw [addTo_zero]
    exact K (keep_regs (hl.1.regs .rbx (.reg .rbx) rfl) (hl.1.regs .r8 (.reg .r8) rfl) (hl.1.regs .r10 (.reg .r10) rfl) (hl.1.regs .rbp (.reg .rbp) rfl) (hl.1.regs .r13 (.reg .r13) rfl))

/-- **A row is added to its lane `q`**: from the division's end (`i` is 516 or 521) to 498. `v` is the place of the row's `Vec`. -/
theorem add_row {q nL : Nat} (V : AddEnv S rt σ T pool wp tb cell sc blocks ps m0 own p N r nT (q * nT) x st.data k) (hN : N < 2 ^ 60) (hNe : N = nL * nT) {v : BitVec 64} (hv : Seen S m0 8 st.data.dmem (v, 24))
    (cont : ∀ st', AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N st.data (addTo f (q * nT) nT x) st'.data → reg st'.data .r12 = reg st.data .r12 → st'.pc = Host.addrOf (k + 498) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (h : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (hP : Els st.data.dmem p N f) (r10 : reg st.data .r10 = v) (rax : reg st.data .rax = BitVec.ofNat 64 q) (r12 : reg st.data .r12 = BitVec.ofNat 64 N)
    (rbx : reg st.data .rbx = p) (w376 : FrWord m0 376 nT st.data) (w8 : WordAt st.data.dmem (v + BitVec.ofNat 64 8) 8 r.toNat) (w16 : WordAt st.data.dmem (v + BitVec.ofNat 64 16) 8 nT)
    (hpc : st.pc = Host.addrOf (k + 516) ∨ st.pc = Host.addrOf (k + 521)) (hr : Reaches s0 st) : Eventually (step1 Host.exe) R st := by
  have hF := V.fits
  have hT : 0 < nT := by have := (own_live h V.inX).2.2.2.2.1; simp only at this; omega
  have h0 : AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N st.data f st.data := ⟨h, .refl, hP, fun _ _ ↦ rfl⟩
  let g := ghosts m0 recFrame [v, BitVec.ofNat 64 q, BitVec.ofNat 64 nT, BitVec.ofNat 64 nT, r, BitVec.ofNat 64 N, p]
  have hqn : nT * q + nT ≤ N := by rw [Nat.mul_comm]; exact hF
  have ec : nT * q = q * nT := Nat.mul_comm _ _
  have vm : BinOp.apply .mul .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 q) = BitVec.ofNat 64 (nT * q) := mul_nat _ _
  have vs : BinOp.apply .sub .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 (nT * q)) = BitVec.ofNat 64 (N - nT * q) := sub_nat (by omega) (by omega)
  have vi : ∀ c : Prop, ∀ [Decidable c], (if c then BitVec.ofNat 64 nT else BitVec.ofNat 64 nT) = BitVec.ofNat 64 nT := fun c _ ↦ ite_self _
  have vd : BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 q))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 q)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = p + BitVec.ofNat 64 (24 * (q * nT)) := by rw [vm, el24_val, ec]
  have rg : ∀ i, ∀ q ∈ (atSe i).regs, reg st.data q.1 = q.2.eval ((atSe i).envAt k g st.data) := by
    intro i q hq
    simp only [atSe, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (show rspOf st.data = _ from h.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr (A := atSe i) (g := g) (k := k) (d := st.data) rfl 0).symm)
    exacts [r10.trans (BitVec.add_zero _).symm, rax, r12, rbx]
  have wd : ∀ i, ∀ w ∈ (atSe i).words, WordAt st.data.dmem (((atSe i).envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval ((atSe i).envAt k g st.data)).toNat := by
    intro i w hw
    simp only [atSe, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 nT).toNat
      rw [nat64 (by omega)]
      exact ProverAsm.Whir.Open.fr_word (n := 8) w376
    · exact w8
    · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 nT).toNat
      rw [nat64 (by omega)]
      exact w16
  rcases hpc with hpc | hpc
  all_goals
    first
    | refine add_idle V.home V.args V.room V.placed V.inP h0 (A := atSe 516) (g := g) (rs := [(v, 24)]) wSe rfl (fun _ hx ↦ List.mem_singleton.mp hx ▸ hv) (List.pairwise_singleton _ _) rfl rfl rfl rfl hpc (rg 516) (wd 516)
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hr (by decide +kernel) ⟨fun c hl _ _ ↦ ?_, fun c hl _ _ ↦ ?_, fun c hl _ _ ↦ ?_, fun c hl hr' K ↦ ?_, fun c hl hr' K ↦ ?_, fun c hl hr' K ↦ ?_, fun c hl hr' K ↦ ?_, trivial⟩
    | refine add_idle V.home V.args V.room V.placed V.inP h0 (A := atSe 521) (g := g) (rs := [(v, 24)]) wSf rfl (fun _ hx ↦ List.mem_singleton.mp hx ▸ hv) (List.pairwise_singleton _ _) rfl rfl rfl rfl hpc (rg 521) (wd 521)
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hr (by decide +kernel) ⟨fun c hl _ _ ↦ ?_, fun c hl _ _ ↦ ?_, fun c hl _ _ ↦ ?_, fun c hl hr' K ↦ ?_, fun c hl hr' K ↦ ?_, fun c hl hr' K ↦ ?_, fun c hl hr' K ↦ ?_, trivial⟩
    · exfalso
      have e : CmpOp.apply .ult .W64 (BitVec.ofNat 64 N) (BinOp.apply .mul .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 q)) = true := hl.2.1.1
      rw [vm, ult_nat (by omega) (by omega), decide_eq_true_eq] at e
      omega
    · exfalso
      have e : ((!CmpOp.apply .ult .W64 (BitVec.ofNat 64 nT) (BinOp.apply .sub .W64 (BitVec.ofNat 64 N) (BinOp.apply .mul .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 q)))) &&
        !CmpOp.apply .eq .W64 (BitVec.ofNat 64 nT) (BinOp.apply .sub .W64 (BitVec.ofNat 64 N) (BinOp.apply .mul .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 q)))) = true := hl.2.1.1
      rw [vm, vs, ult_nat (by omega) (by omega), eq_nat (by omega) (by omega)] at e
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at e
      omega
    · exfalso
      have e : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (if (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 nT)) = true then BitVec.ofNat 64 nT else BitVec.ofNat 64 nT) (if (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 nT)) = true then BitVec.ofNat 64 nT else BitVec.ofNat 64 nT)) (BitVec.ofNat 64 0) = true := hl.2.1.1
      rw [vi, ProverAsm.Whir.Open.andW, eq_nat (by omega) (by decide), decide_eq_true_eq] at e
      omega
    all_goals
      have K1 := K (keep_regs ((hl.1.regs .rbx (.var 24) rfl).trans rbx.symm) (hl.1.regs .r8 (.reg .r8) rfl) ((hl.1.regs .r10 (.ptr 1 0) rfl).trans ((BitVec.add_zero _).trans r10.symm)) (hl.1.regs .rbp (.reg .rbp) rfl) (hl.1.regs .r13 (.reg .r13) rfl))
      have r12' : reg c.data .r12 = reg st.data .r12 := (hl.1.regs .r12 (.var 23) rfl).trans r12.symm
      have r11' : reg c.data .r11 = r := hl.1.regs .r11 (.var 22) rfl
      have rdi' := (hl.1.regs .rdi _ rfl).trans vd
      have rdx' : reg c.data .rdx = BitVec.ofNat 64 nT := (hl.1.regs .rdx _ rfl).trans (vi _)
      first
      | exact add_rest V hN cont hT (by rw [addTo_zero]; exact K1) (.inl ⟨hl.2.2, rfl⟩) rdi' r11' rdx' r12' hr'
      | refine add_vec V hN ?_ (fun st' a1 a2 a3 a4 ↦ cont st' a1 (a2.trans r12') a3 a4) K1 rdi' r11' rdx' hl.2.2 hr'
        have e : CmpOp.apply .ult .W64 (if (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 nT)) = true then BitVec.ofNat 64 nT else BitVec.ofNat 64 nT) (BitVec.ofNat 64 4) = false := by first | exact hl.2.1.2.1 | exact hl.2.1.2.2.1
        rw [vi, ult_nat (by omega) (by decide), decide_eq_false_iff_not] at e
        omega

end

#guard_axioms add_rest
#guard_axioms add_vec
#guard_axioms add_row

end ProverAsm.Whir.Rec.Zero
