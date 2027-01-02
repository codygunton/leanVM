module

public import ProverAsm.Whir.Rec.Zero.BodyWalk
public import ProverAsm.Whir.Rec.Zero.SumWalks
public import ProverAsm.Whir.Rec.Zero.SumModel
public import ProverX64V3Clmul.Whir.Project.Mem
public import ProverAsm.Whir.Rec.Kit.Stage
import ProverAsm.Whir.Rec.Zero.EntryArith
import all ProverAsm.Whir.Rec.Zero.SumWalks
import ProverAsm.Whir.Rec.Zero.TermsMem
import ProverAsm.Whir.Rec.Zero.LoneLoop
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Commit.Part1
import ProverAsm.Whir.Open.Calls.Bytes
import ProverAsm.Runtime.X64.Hrk.Kit
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# One row of the projection is added to its lane (x86-64)

`AddAt`: `P` holds `f`, all else is as in the state `m1` at the row's start. `add_leaf`: what a turn of either loop leaves. `vec_loop`, `one_loop`: the two loops, from 579 and from 559 to 498.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Open (itAt BdStay bd_of ck_walk Seen ghosts frameReg frame_slot own_live own_eq own_nodup addW)
open ProverAsm.Commit.X64.Keep (add_nat eq_nat ult_nat sub_nat)
open ProverX64V3Clmul.Whir.Project ProverX64V3Clmul.Whir.Project.Walk
open ProverX64V3Clmul.Whir.ChunkWalk (limb limb_add toNat_off)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **`P` at `p` holds `f`**; the saved registers of the loops, the other blocks and the frame are as in `m1`. -/
structure AddAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (p : BitVec 64) (N : Nat) (m1 : MachineData) (f : Nat → E) (m : MachineData) : Prop where
  ck : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own m
  stay : BdStay m0 recFrame ps [] (own.filter (· ∉ [(p, 24 * N)])) m1.dmem m.dmem
  els : Els m.dmem p N f
  regs : ∀ r ∈ [Reg64.rbx, .r8, .r10, .rbp, .r13], reg m r = reg m1 r

/-- **A row's surroundings**: the code, `P`'s block and the row's, which holds `x`. -/
structure AddEnv [Host] (S : Nat) (rt : Runtime) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (own : List (BitVec 64 × Nat)) (p : BitVec 64) (N : Nat)
    (r : BitVec 64) (nT s : Nat) (x : Nat → E) (m1 : MachineData) (k : Nat) : Prop where
  home : Home rt S σ T pool wp tb cell sc blocks ps m0
  args : Args σ T pool wp tb cell sc blocks ps m0 8
  room : recFrame + 8 ≤ S
  placed : Placed recCode k
  inP : (p, 24 * N) ∈ own
  inX : (r, 24 * nT) ∈ own
  ne : (r, 24 * nT) ≠ (p, 24 * N)
  row : Els m1.dmem r nT x
  fits : s + nT ≤ N

end

public section

/-- An element's address, as the code makes it. -/
theorem el24_val (b : BitVec 64) (i : Nat) : BinOp.apply .add .W64 b (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
    b + BitVec.ofNat 64 (24 * i) := by
  rw [mul_nat, add_nat, mul_nat, addW]
  congr 2
  omega

theorem off_add (b : BitVec 64) (i j : Nat) : b + BitVec.ofNat 64 i + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (i + j) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **`c` more elements are added**: what the new words of `P` say, all else the same. -/
theorem els_add {d d' : DataMem} {p r : BitVec 64} {N s j c nT : Nat} {f x : Nat → E} (hP : Els d p N (addTo f s j x)) (hX : Els d r nT x) (hj : j + c ≤ nT)
    (hnew : ∀ i < c, ∀ l < 3, ∀ u v, W8 d (p + BitVec.ofNat 64 (24 * (s + j)) + BitVec.ofNat 64 (24 * i + 8 * l)) u → W8 d (r + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 (24 * i + 8 * l)) v →
      W8 d' (p + BitVec.ofNat 64 (24 * (s + j)) + BitVec.ofNat 64 (24 * i + 8 * l)) (u ^^^ v))
    (hrest : ∀ i < 24 * N, ¬ (24 * (s + j) ≤ i ∧ i < 24 * (s + j) + 24 * c) → d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : Els d' p N (addTo f s (j + c) x) := fun i hi l hl ↦ by
  rw [addTo_add]
  by_cases h : s + j ≤ i ∧ i < s + j + c
  · rw [ite_eq_left h, limb_add]
    have e : 24 * (s + j) + (24 * (i - (s + j)) + 8 * l) = 24 * i + 8 * l := by omega
    have e' : 24 * j + (24 * (i - (s + j)) + 8 * l) = 24 * (i - s) + 8 * l := by omega
    have := hnew (i - (s + j)) (by omega) l hl (limb (addTo f s j x i) l) (limb (x (i - s)) l) (by rw [off_add, e]; exact hP i hi l hl) (by rw [off_add, e']; exact hX (i - s) (by omega) l hl)
    rwa [off_add, e] at this
  · rw [ite_eq_right h]
    exact (hP i hi l hl).same fun t ht ↦ by
      rw [off_add]
      exact hrest _ (by omega) (by omega)

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 m1 : MachineData}
  {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st : MachineState} {p r : BitVec 64} {N nT s : Nat} {f x : Nat → E} {R : MachineState → Prop}

/-- The row, while the sums are made. -/
theorem AddEnv.still (V : AddEnv S rt σ T pool wp tb cell sc blocks ps m0 own p N r nT s x m1 k) {f : Nat → E} {m : MachineData} (h : AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 f m) : Els m.dmem r nT x :=
  V.row.same fun _ hi ↦ h.stay.own (r, 24 * nT) (List.mem_filter.mpr ⟨V.inX, decide_eq_true fun e ↦ V.ne (List.mem_singleton.mp e)⟩) _ (inRange_lt' hi)

/-- **A turn** of `c` elements: a walk from a cut with the elements of `P` as region 1 and the row's as region 2. `y` says what each leaf must have; `next` gets the new sums. -/
theorem add_turn (V : AddEnv S rt σ T pool wp tb cell sc blocks ps m0 own p N r nT s x m1 k) {j c : Nat} (h : AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 (addTo f s j x) st.data) (hc : 0 < c) (hj : j + c ≤ nT)
    {A : Cut2} {g : Nat → BitVec 64} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts A.i A.S = some lv)
    (hA : A.regions g = [frameReg m0 recFrame 8, (p + BitVec.ofNat 64 (24 * (s + j)), 24 * c), (r + BitVec.ofNat 64 (24 * j), 24 * c)]) (hv : A.vregs = []) (hbd : A.bounds = []) (hwd : A.words = []) (hlb : A.labels = []) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : ∀ q ∈ A.regs, reg st.data q.1 = q.2.eval (A.envAt k g st.data)) (hal : ∀ q ∈ A.aliases, q.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st)
    (hlf : ∀ lf ∈ lv, lf.S.reg .rsp = some (.ptr 0 8) ∧ writesWithin lf.S [(1, 0, 24 * c)] = true ∧ wal lf.S 1 = true ∧ (∀ i < c, ∀ l < 3, wok lf.S 1 (24 * i + 8 * l) = true ∧
      wat lf.S 1 (24 * i + 8 * l) = .bin .xor .W64 (.load 1 (24 * i + 8 * l) 8) (.load 2 (24 * i + 8 * l) 8)) ∧ ∀ q ∈ [Reg64.rbx, .r8, .r10, .rbp, .r13], lf.S.reg q = some (.reg q))
    (next : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 (addTo f s (j + c) x) st'.data → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  have H := V.home
  have hAr := V.args
  have hS := V.room
  have b := bd_of H hS (by decide) h.ck
  have hnw : NoWrap p (24 * N) := (own_live h.ck V.inP).2.1
  have hxw : NoWrap r (24 * nT) := (own_live h.ck V.inX).2.1
  have hF := V.fits
  have h1 : (A.regions g)[1]? = some (p + BitVec.ofNat 64 (24 * (s + j)), 24 * c) := by rw [hA]; rfl
  have h2 : (A.regions g)[2]? = some (r + BitVec.ofNat 64 (24 * j), 24 * c) := by rw [hA]; rfl
  have b1 : (A.envAt k g st.data).base 1 = p + BitVec.ofNat 64 (24 * (s + j)) := congrArg (fun o ↦ (o.map (·.1)).getD 0) h1
  have b2 : (A.envAt k g st.data).base 2 = r + BitVec.ofNat 64 (24 * j) := congrArg (fun o ↦ (o.map (·.1)).getD 0) h2
  have i1 : ∀ q, InRange (p + BitVec.ofNat 64 (24 * (s + j))) (24 * c) q → InRange p (24 * N) q := fun q hq ↦ range_part (o := 24 * (s + j)) (by omega) hq
  have i2 : ∀ q, InRange (r + BitVec.ofNat 64 (24 * j)) (24 * c) q → InRange r (24 * nT) q := fun q hq ↦ range_part (o := 24 * j) (by omega) hq
  have s1 : Seen S m0 8 st.data.dmem (p + BitVec.ofNat 64 (24 * (s + j)), 24 * c) := b.seen H hAr V.inP (o := 24 * (s + j)) (n := 24 * c) (by omega) (by omega)
  have s2 : Seen S m0 8 st.data.dmem (r + BitVec.ofNat 64 (24 * j), 24 * c) := b.seen H hAr V.inX (o := 24 * j) (n := 24 * c) (by omega) (by omega)
  refine ck_walk (rs := [(p + BitVec.ofNat 64 (24 * (s + j)), 24 * c), (r + BitVec.ofNat 64 (24 * j), 24 * c)]) (g := g) H hS hAr V.placed h.ck (by decide) [(p, 24 * N)] (fun b hb ↦ List.mem_singleton.mp hb ▸ V.inP) hw
    (by rw [hv]; exact fun _ hx ↦ absurd hx List.not_mem_nil) (by rw [hbd]; exact fun _ hx ↦ absurd hx List.not_mem_nil) hA ?_ ?_ hpc hregs (by rw [hwd]; exact fun _ hx ↦ absurd hx List.not_mem_nil)
    (by rw [hlb]; exact fun _ hx ↦ absurd hx List.not_mem_nil) hal hret hr (allOf_of_forall fun lf hm st' hl hr' K ↦ mem_of_allOf next hm st' hl hr' ?_)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact s1
    · exact List.mem_singleton.mp hb ▸ s2
  · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hb]
    exact Fragment.apart_of_disjoint s1.pos s2.pos s1.noWrap s2.noWrap fun q hq hq' ↦ V.ne (own_eq h.ck V.inX V.inP (i2 q hq') (i1 q hq))
  obtain ⟨x1, x2, x3, x4, x5⟩ := hlf lf hm
  obtain ⟨c1, c2, c3⟩ := K (o := 8) (f' := recFrame) [(1, 0, 24 * c)] x1 (by omega) x2 fun q hq ↦ .inr (by
    rw [List.mem_singleton.mp hq]
    refine ⟨by show (1 : Nat) ≠ 0; decide, fun b n hb ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.symm.trans hb))
    exact ⟨Nat.le_refl _, _, List.mem_singleton_self _, i1⟩)
  refine ⟨c1, h.stay.trans c2, els_add h.els (V.still h) hj (fun i hi l hl' u v hu hv ↦ ?_) (fun i hi hn ↦ ?_), fun q hq ↦ (hl.1.regs q _ (x5 q hq)).trans (h.regs q hq)⟩
  · have := wrote8 hl.1 h1 (o := 24 * i + 8 * l) (by omega) (by omega) x3 (x4 i hi l hl').1
    rw [(x4 i hi l hl').2] at this
    rw [← load8 (env := A.envAt k g st.data) b1 hu, ← load8 (env := A.envAt k g st.data) b2 hv]
    exact this
  · refine c3 _ (h.ck.own_stk H V.inP (inRange_lt' hi)) fun q hq _ b n hb hx ↦ hn ?_
    rw [List.mem_singleton.mp hq] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.symm.trans hb))
    rw [inRange_iff s1.noWrap] at hx
    unfold NoWrap at hnw
    rw [toNat_off (a := p) hnw hi, toNat_off (a := p) hnw (by omega)] at hx
    simp only at hx
    omega

/-- **The single turns**: from element `j` of the row (559) to its end (498). -/
theorem one_loop (V : AddEnv S rt σ T pool wp tb cell sc blocks ps m0 own p N r nT s x m1 k) (hN : N < 2 ^ 60)
    (cont : ∀ st', AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 (addTo f s nT x) st'.data → reg st'.data .r12 = reg st.data .r12 → st'.pc = Host.addrOf (k + 498) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (t j : Nat) (c : MachineState), j + t + 1 = nT → AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 (addTo f s j x) c.data → reg c.data .rax = BitVec.ofNat 64 j → reg c.data .rdi = p + BitVec.ofNat 64 (24 * s) →
      reg c.data .rsi = r + BitVec.ofNat 64 (24 * j + 16) → reg c.data .rdx = BitVec.ofNat 64 (t + 1) → reg c.data .r12 = reg st.data .r12 → c.pc = Host.addrOf (k + 559) → Reaches s0 c → Eventually (step1 Host.exe) R c := by
  have hF := V.fits
  intro t
  induction t with
  | zero | succ t ih =>
    intro j c hj h rax rdi rsi rdx r12 hpc hr
    let g := ghosts m0 recFrame [p + BitVec.ofNat 64 (24 * (s + j)), r + BitVec.ofNat 64 (24 * j), BitVec.ofNat 64 j, p + BitVec.ofNat 64 (24 * s), reg c.data .rdx]
    refine add_turn (c := 1) V h (by decide) (by omega) (A := atSk) (g := g) wSk rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨trivial, trivial, trivial⟩ hr (fun lf hlf ↦ ?_) ⟨fun st' hl hr' h' ↦ ?_, fun st' hl hr' h' ↦ ?_, trivial⟩
    · intro q hq
      simp only [atSk, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact (show rspOf c.data = _ from h.ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr (A := atSk) (g := g) (k := k) (d := c.data) rfl 0).symm)
      · exact rax
      · exact rdi
      · exact rsi.trans (off_add _ _ _).symm
      · rfl
    · intro q hq
      rw [List.mem_singleton.mp hq]
      show BinOp.apply .add .W64 (p + BitVec.ofNat 64 (24 * s)) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
        p + BitVec.ofNat 64 (24 * (s + j)) + 0#64
      rw [el24_val, off_add, BitVec.add_zero, Nat.mul_add]
    · revert lf; decide +kernel
    · have e : (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg c.data .rdx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = true := hl.2.1.1
      rw [rdx, sub_nat (by omega) (by omega), eq_nat (by omega) (by decide)] at e
      first
      | (exfalso; simp at e; done)
      | refine ih (j + 1) st' (by omega) h' ?_ ((hl.1.regs .rdi _ rfl).trans rfl) ?_ ?_ ((hl.1.regs .r12 _ rfl).trans r12) hl.2.2 hr'
        · refine (hl.1.regs .rax _ rfl).trans ?_
          show BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = _
          rw [add_nat]
        · refine (hl.1.regs .rsi _ rfl).trans ?_
          show r + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 40 = _
          rw [off_add]; rfl
        · refine (hl.1.regs .rdx _ rfl).trans ?_
          show BinOp.apply .sub .W64 (reg c.data .rdx) (BitVec.ofNat 64 1) = _
          rw [rdx, sub_nat (by omega) (by omega)]; rfl
    · have e : (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg c.data .rdx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = false := hl.2.1.1
      rw [rdx, sub_nat (by omega) (by omega), eq_nat (by omega) (by decide)] at e
      first
      | exact cont st' (by rwa [show j + 1 = nT by omega] at h') ((hl.1.regs .r12 _ rfl).trans r12) hl.2.2 hr'
      | exact absurd e (by simp)

/-- **The vector turns**: from element `j` of the row (579), four at a time, to the row's end (498) or to the single turns (553). -/
theorem vec_loop (V : AddEnv S rt σ T pool wp tb cell sc blocks ps m0 own p N r nT s x m1 k) (hN : N < 2 ^ 60)
    (cont : ∀ st' j, AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 (addTo f s j x) st'.data → reg st'.data .r12 = reg st.data .r9 → (j = nT ∧ st'.pc = Host.addrOf (k + 498) ∨ j < nT ∧ st'.pc = Host.addrOf (k + 553) ∧
      reg st'.data .rax = BitVec.ofNat 64 j ∧ reg st'.data .rdi = p + BitVec.ofNat 64 (24 * s) ∧ reg st'.data .r11 = r ∧ reg st'.data .rdx = BitVec.ofNat 64 nT) → Reaches s0 st' → Eventually (step1 Host.exe) R st') {M : Nat} (hM : M ≤ nT) :
    ∀ (t j : Nat) (c : MachineState), j + 4 * (t + 1) = M → AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p N m1 (addTo f s j x) c.data → reg c.data .r15 = BitVec.ofNat 64 j → reg c.data .rdi = p + BitVec.ofNat 64 (24 * s) →
      reg c.data .rsi = r + BitVec.ofNat 64 (24 * j) → reg c.data .r14 = BitVec.ofNat 64 (4 * (t + 1)) → reg c.data .rax = BitVec.ofNat 64 M → reg c.data .rdx = BitVec.ofNat 64 nT → reg c.data .r11 = r → reg c.data .r9 = reg st.data .r9 →
      c.pc = Host.addrOf (k + 579) → Reaches s0 c → Eventually (step1 Host.exe) R c := by
  have hF := V.fits
  intro t
  induction t with
  | zero | succ t ih =>
    intro j c hj h r15 rdi rsi r14 rax rdx r11 r9 hpc hr
    let g := ghosts m0 recFrame [p + BitVec.ofNat 64 (24 * (s + j)), r + BitVec.ofNat 64 (24 * j), BitVec.ofNat 64 j, p + BitVec.ofNat 64 (24 * s), reg c.data .r14, BitVec.ofNat 64 M, BitVec.ofNat 64 nT]
    have e14 : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (reg c.data .r14) = reg c.data .r14 - BitVec.ofNat 64 4 := by
      rw [addW, BitVec.add_comm, BitVec.sub_eq_add_neg]; rfl
    have hsub : ∀ u, u < 2 ^ 62 → BitVec.ofNat 64 (4 * (u + 1)) - BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * u) := fun u _ ↦ by
      rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_sub_cancel]
    refine add_turn (c := 4) V h (by decide) (by omega) (A := atSh) (g := g) wSh rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨trivial, trivial, trivial, trivial⟩ hr (fun lf hlf ↦ ?_)
      ⟨fun st' hl hr' h' ↦ ?_, fun st' hl hr' h' ↦ ?_, fun st' hl hr' h' ↦ ?_, trivial⟩
    · intro q hq
      simp only [atSh, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (show rspOf c.data = _ from h.ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr (A := atSh) (g := g) (k := k) (d := c.data) rfl 0).symm)
      · exact r15
      · exact rdi
      · exact rsi.trans (BitVec.add_zero _).symm
      · rfl
      · exact rax
      · exact rdx
    · intro q hq
      rw [List.mem_singleton.mp hq]
      show BinOp.apply .add .W64 (p + BitVec.ofNat 64 (24 * s)) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
        p + BitVec.ofNat 64 (24 * (s + j)) + 0#64
      rw [el24_val, off_add, BitVec.add_zero, Nat.mul_add]
    · revert lf; decide +kernel
    · have e : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (reg c.data .r14)) (BitVec.ofNat 64 0))) = true := hl.2.1.1
      rw [e14, r14, hsub _ (by omega), eq_nat (by omega) (by decide)] at e
      first
      | (exfalso; simp at e; done)
      | refine ih (j + 4) st' (by omega) h' ?_ ((hl.1.regs .rdi _ rfl).trans rfl) ?_ ?_ ((hl.1.regs .rax _ rfl).trans rfl) ((hl.1.regs .rdx _ rfl).trans rfl) ((hl.1.regs .r11 _ rfl).trans r11) ((hl.1.regs .r9 _ rfl).trans r9) hl.2.2 hr'
        · refine (hl.1.regs .r15 _ rfl).trans ?_
          show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 j) = _
          rw [add_nat, Nat.add_comm]
        · refine (hl.1.regs .rsi _ rfl).trans ?_
          show r + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 96 = _
          rw [off_add]; rfl
        · refine (hl.1.regs .r14 _ rfl).trans ?_
          show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (reg c.data .r14) = _
          rw [e14, r14, hsub _ (by omega)]
    · have e : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (reg c.data .r14)) (BitVec.ofNat 64 0))) = false := hl.2.1.2.1
      rw [e14, r14, hsub _ (by omega), eq_nat (by omega) (by decide)] at e
      have e2 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 M) = true := hl.2.1.1
      rw [eq_nat (by omega) (by omega), decide_eq_true_eq] at e2
      first
      | exact cont st' nT (by rwa [show j + 4 = nT by omega] at h') ((hl.1.regs .r12 (.reg .r9) rfl).trans r9) (.inl ⟨rfl, hl.2.2⟩) hr'
      | exact absurd e (by simp)
    · have e : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551612) (reg c.data .r14)) (BitVec.ofNat 64 0))) = false := hl.2.1.2.1
      rw [e14, r14, hsub _ (by omega), eq_nat (by omega) (by decide)] at e
      have e2 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 nT) (BitVec.ofNat 64 M) = false := hl.2.1.1
      rw [eq_nat (by omega) (by omega), decide_eq_false_iff_not] at e2
      first
      | exact cont st' M (by rwa [show j + 4 = M by omega] at h') ((hl.1.regs .r12 (.reg .r9) rfl).trans r9)
          (.inr ⟨by omega, hl.2.2, (hl.1.regs .rax _ rfl).trans rfl, (hl.1.regs .rdi _ rfl).trans rfl, (hl.1.regs .r11 _ rfl).trans r11, (hl.1.regs .rdx _ rfl).trans rfl⟩) hr'
      | exact absurd e (by simp)

end

end

#guard_axioms els_add
#guard_axioms add_turn
#guard_axioms one_loop
#guard_axioms vec_loop

end ProverAsm.Whir.Rec.Zero
