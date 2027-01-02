module

public import ProverAsm.Whir.Rec.Zero.SumRow
import all ProverAsm.Whir.Rec.Zero.SumWalks
import ProverAsm.Whir.Rec.Zero.EntryArith
import ProverAsm.Whir.Rec.Zero.EntryKit
import ProverAsm.Whir.Rec.Zero.LoneLoop
import ProverAsm.Whir.Rec.Zero.TermsMem
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Commit.Part1
import ProverAsm.Whir.Open.Calls.Bytes
import ProverAsm.Runtime.X64.Hrk.Kit
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The loop over the rows of the projection (x86-64)

`SumEnv`: `n` rows of `nT` elements, `nR` per lane, whose `Vec`s are in the output at `out`; the sums go to `P` at `p`. `SumsAt t`: the loop's head (503) before row `t`. `sums_loop`: from there to 598, `P` holds the sum of all rows.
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

@[expose] public section

/-- **The rows' surroundings**, `m1` the state at the loop's start. -/
structure SumEnv [Host] (S : Nat) (rt : Runtime) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (own : List (BitVec 64 × Nat)) (p : BitVec 64) (nL nT nR : Nat)
    (out : BitVec 64) (pn : Nat → BitVec 64) (rows : Nat → Array E) (m1 : MachineData) (k : Nat) : Prop where
  home : Home rt S σ T pool wp tb cell sc blocks ps m0
  args : Args σ T pool wp tb cell sc blocks ps m0 8
  room : recFrame + 8 ≤ S
  placed : Placed recCode k
  inP : (p, 24 * (nL * nT)) ∈ own
  inO : (out, 24 * (nL * nR)) ∈ own
  neO : (out, 24 * (nL * nR)) ≠ (p, 24 * (nL * nT))
  inR : ∀ t < nL * nR, (pn t, 24 * nT) ∈ own ∧ (pn t, 24 * nT) ≠ (p, 24 * (nL * nT))
  outR : ∀ t < nL * nR, RowAt m1.dmem (out + BitVec.ofNat 64 (24 * t)) (pn t) (rows t)
  size : ∀ t, (rows t).size = nT
  small : nL * nT < 2 ^ 60 ∧ nL * nR < 2 ^ 32 ∧ 0 < nR ∧ nR < 2 ^ 32
  w288 : FrWord m0 288 nR m1
  w376 : FrWord m0 376 nT m1

/-- **Before row `t`**: `P` holds the sum of the first `t` rows. -/
structure SumsAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (p : BitVec 64) (nL nT nR : Nat) (out : BitVec 64) (rows : Nat → Array E) (m1 : MachineData) (t : Nat) (m : MachineData) : Prop where
  ck : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own m
  stay : BdStay m0 recFrame ps [] (own.filter (· ∉ [(p, 24 * (nL * nT))])) m1.dmem m.dmem
  els : Els m.dmem p (nL * nT) (rowsSum rows nR nT t)
  rbx : reg m .rbx = p
  r12 : reg m .r12 = BitVec.ofNat 64 (nL * nT)
  r13 : reg m .r13 = BitVec.ofNat 64 (nL * nR)

end

public section

/-- A row's elements, limb by limb. -/
theorem els_of_row {d : DataMem} {a q : BitVec 64} {r : Array E} (h : RowAt d a q r) : Els d q r.size fun j ↦ r.getD j 0 := fun i hi l hl t ht ↦ by
  rw [off_add, h.2.2.2 _ (by omega), show (24 * i + 8 * l + t) / 24 = i by omega, show (24 * i + 8 * l + t) % 24 = 8 * l + t by omega, ProverX64V3Clmul.Whir.ChunkWalk.byte_toBytes _ (by omega), show (8 * l + t) / 8 = l by omega,
    show (8 * l + t) % 8 = t by omega]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 m1 : MachineData}
  {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {s0 st : MachineState} {p out : BitVec 64} {nL nT nR : Nat} {pn : Nat → BitVec 64} {rows : Nat → Array E} {R : MachineState → Prop}

/-- The rows, while the sums are made. -/
theorem SumEnv.row (V : SumEnv S rt σ T pool wp tb cell sc blocks ps m0 own p nL nT nR out pn rows m1 k) {t : Nat} (ht : t < nL * nR) {d : DataMem} (h : BdStay m0 recFrame ps [] (own.filter (· ∉ [(p, 24 * (nL * nT))])) m1.dmem d) :
    RowAt d (out + BitVec.ofNat 64 (24 * t)) (pn t) (rows t) :=
  rowAt_keep (V.outR t ht) (fun q hq ↦ h.own _ (List.mem_filter.mpr ⟨V.inO, decide_eq_true fun e ↦ V.neO (List.mem_singleton.mp e)⟩) q (range_part (o := 24 * t) (by omega) hq))
    fun q hq ↦ h.own _ (List.mem_filter.mpr ⟨(V.inR t ht).1, decide_eq_true fun e ↦ (V.inR t ht).2 (List.mem_singleton.mp e)⟩) q (V.size t ▸ hq)

/-- **Row `t` is added**: from 503 to 498. -/
theorem sums_row (V : SumEnv S rt σ T pool wp tb cell sc blocks ps m0 own p nL nT nR out pn rows m1 k) {t : Nat} (ht : t < nL * nR) (h : SumsAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p nL nT nR out rows m1 t st.data)
    (r10 : reg st.data .r10 = out + BitVec.ofNat 64 (24 * t)) (r8 : reg st.data .r8 = BitVec.ofNat 64 t) (hpc : st.pc = Host.addrOf (k + 503)) (hr : Reaches s0 st)
    (cont : ∀ st', SumsAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p nL nT nR out rows m1 (t + 1) st'.data → (∀ r ∈ [Reg64.r8, .r10, .rbp], reg st'.data r = reg st.data r) → st'.pc = Host.addrOf (k + 498) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have H := V.home
  have hS := V.room
  obtain ⟨z1, z2, z3, z4⟩ := V.small
  have hq : t / nR < nL := Nat.div_lt_of_lt_mul (Nat.mul_comm nL nR ▸ ht)
  have hoff : nT + t / nR * nT ≤ nL * nT := by rw [Nat.add_comm, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
  have hio : 24 * t + 24 ≤ 24 * (nL * nR) := by omega
  have how := (own_live h.ck V.inO).2.1
  have w288 : FrWord m0 288 nR st.data := h.stay.frame.word (by decide) (by decide) V.w288
  have h0 : AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p (nL * nT) st.data (rowsSum rows nR nT t) st.data := ⟨h.ck, .refl, h.els, fun _ _ ↦ rfl⟩
  -- After the division.
  have go : ∀ (w : Width) (i : Nat) (c : MachineState), w = .W64 ∧ i = 515 ∨ w = .W32 ∧ i = 520 → t < 2 ^ w.bits → nR < 2 ^ w.bits → recCode[i]? = some (divDir w .rsi) → AddAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p (nL * nT) st.data (rowsSum rows nR nT t) c.data →
      reg c.data .rdx = 0 → reg c.data .rax = BitVec.ofNat 64 t → reg c.data .rsi = BitVec.ofNat 64 nR → reg c.data .r12 = reg st.data .r12 → c.pc = Host.addrOf (k + i) → Reaches s0 c → Eventually (step1 Host.exe) R c := by
    intro w i c hwi b1 b2 hi hc rdx rax rsi r12 hpc hr
    have hwd : w = .W64 ∨ w = .W32 := hwi.imp (·.1) (·.1)
    have lo : ∀ x, x < 2 ^ w.bits → (low w (BitVec.ofNat 64 x)).toNat = x := fun x hx ↦ by
      rcases hwd with rfl | rfl <;> simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at hx ⊢ <;> omega
    refine div_regs V.placed hwd.symm hi hpc rdx (fun h0 ↦ ?_) hr fun c2 p2 e1 e2 e3 e4 _ hr2 ↦ ?_
    · rw [rsi] at h0
      have := congrArg BitVec.toNat h0
      rw [lo _ b2, show (0 : BitVec w.bits).toNat = 0 by rcases hwd with rfl | rfl <;> rfl] at this
      omega
    have ck2 : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own c2.data :=
      hc.ck.walk H (by omega) ((e3 .rsp (by decide) (by decide)).trans hc.ck.rsp) e2 (fun q hq ↦ by rw [e1]; exact hq) (W := fun _ ↦ False) (fun q _ ↦ by rw [e1]) fun _ h ↦ h.elim
    have st2 : BdStay m0 recFrame ps [] (own.filter (· ∉ [(p, 24 * (nL * nT))])) m1.dmem c2.data.dmem := by rw [e1]; exact h.stay.trans hc.stay
    have kr : ∀ r ∈ [Reg64.rbx, .r8, .r10, .rbp, .r13], reg c2.data r = reg st.data r := fun r hr ↦ (e3 r (by rintro rfl; simp at hr) (by rintro rfl; simp at hr)).trans (hc.regs r hr)
    obtain ⟨-, x1, x2, -⟩ := V.row ht st2
    have hz : (out + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 0) = out + BitVec.ofNat 64 (24 * t) := BitVec.add_zero _
    have V2 : AddEnv S rt σ T pool wp tb cell sc blocks ps m0 own p (nL * nT) (pn t) nT (t / nR * nT) (fun j ↦ (rows t).getD j 0) c2.data k :=
      ⟨H, V.args, hS, V.placed, V.inP, (V.inR t ht).1, (V.inR t ht).2, by have := els_of_row (V.row ht st2); rwa [V.size t] at this, by omega⟩
    refine add_row (nL := nL) V2 z1 rfl ((bd_of H hS (by decide) ck2).seen H V.args V.inO (o := 24 * t) (n := 24) hio (by decide)) (fun st' a1 a2 a3 a4 ↦ ?_) ck2 (by rw [e1]; exact hc.els) ((kr .r10 (by simp)).trans r10)
      (e4.trans (by rw [rax, rsi, (udiv_any hwd b1 b2).1])) ((e3 .r12 (by decide) (by decide)).trans (r12.trans h.r12)) ((kr .rbx (by simp)).trans h.rbx) (st2.frame.word (by decide) (by decide) V.w376) x1 (V.size t ▸ x2)
      (hwi.imp (fun e ↦ ?_) fun e ↦ ?_) hr2
    · refine cont st' ⟨a1.ck, st2.trans a1.stay, a1.els, (a1.regs .rbx (by simp)).trans ((kr .rbx (by simp)).trans h.rbx), a2.trans ((e3 .r12 (by decide) (by decide)).trans (r12.trans h.r12)), (a1.regs .r13 (by simp)).trans ((kr .r13 (by simp)).trans h.r13)⟩
        (fun r hr ↦ ?_) a3 a4
      have hr' : r ∈ [Reg64.rbx, .r8, .r10, .rbp, .r13] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp
      exact (a1.regs r hr').trans (kr r hr')
    all_goals
      obtain rfl := e.2
      exact p2
  let g := ghosts m0 recFrame [out + BitVec.ofNat 64 (24 * t), BitVec.ofNat 64 t, BitVec.ofNat 64 nR]
  refine add_idle H V.args hS V.placed V.inP h0 (A := atSd) (g := g) (rs := []) wSd rfl (fun _ hx ↦ absurd hx List.not_mem_nil) List.Pairwise.nil rfl rfl rfl rfl hpc ?_ ?_ ⟨trivial, trivial, trivial, trivial, trivial⟩ hr (by decide +kernel)
    ⟨fun c hl _ _ ↦ ?_, fun c hl _ _ ↦ ?_, fun c hl hr' K ↦ ?_, fun c hl hr' K ↦ ?_, trivial⟩
  · intro q hq
    simp only [atSd, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (show rspOf st.data = _ from h.ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr (A := atSd) (g := g) (k := k) (d := st.data) rfl 0).symm)
    exacts [r10, r8]
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 nR).toNat
    rw [nat64 (by omega)]
    exact ProverAsm.Whir.Open.fr_word (n := 8) w288
  · exfalso
    have e : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (out + BitVec.ofNat 64 (24 * t)) (out + BitVec.ofNat 64 (24 * t))) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [ProverAsm.Whir.Open.andW] at e
    have e2 : out + BitVec.ofNat 64 (24 * t) = 0 := (ProverAsm.Whir.Rec.Weights.is_eq e).mpr rfl
    have hne : out ≠ 0 := (own_live h.ck V.inO).2.2.1
    have hw : NoWrap out (24 * (nL * nR)) := how
    have := ProverX64V3Clmul.Whir.ChunkWalk.toNat_off hw (i := 24 * t) (by omega)
    rw [e2] at this
    exact hne (BitVec.eq_of_toNat_eq (by rw [show (0 : BitVec 64).toNat = 0 from rfl] at this ⊢; omega))
  · exfalso
    have e : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 nR) (BitVec.ofNat 64 nR)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [ProverAsm.Whir.Open.andW, eq_nat (by omega) (by decide), decide_eq_true_eq] at e
    omega
  · have e : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 nR)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    obtain ⟨b1, b2⟩ := halves (by omega) (by omega) ((ProverAsm.Whir.Rec.Weights.is_eq e).mpr rfl)
    exact go .W32 520 c (.inr ⟨rfl, rfl⟩) b1 b2 (by decide +kernel) (K (keep_regs (hl.1.regs .rbx (.reg .rbx) rfl) ((hl.1.regs .r8 (.var 19) rfl).trans r8.symm) ((hl.1.regs .r10 (.var 18) rfl).trans r10.symm) (hl.1.regs .rbp (.reg .rbp) rfl) (hl.1.regs .r13 (.reg .r13) rfl)))
      (hl.1.regs .rdx (.lit 0) rfl) ((hl.1.regs .rax (.un .trunc .W32 (.var 19)) rfl).trans (trunc32 b1)) (hl.1.regs .rsi (.var 20) rfl) (hl.1.regs .r12 (.reg .r12) rfl) hl.2.2 hr'
  · exact go .W64 515 c (.inl ⟨rfl, rfl⟩) (by show t < 2 ^ 64; omega) (by show nR < 2 ^ 64; omega) (by decide +kernel)
      (K (keep_regs (hl.1.regs .rbx (.reg .rbx) rfl) ((hl.1.regs .r8 (.var 19) rfl).trans r8.symm) ((hl.1.regs .r10 (.var 18) rfl).trans r10.symm) (hl.1.regs .rbp (.reg .rbp) rfl) (hl.1.regs .r13 (.reg .r13) rfl)))
      (hl.1.regs .rdx (.lit 0) rfl) (hl.1.regs .rax (.var 19) rfl) (hl.1.regs .rsi (.var 20) rfl) (hl.1.regs .r12 (.reg .r12) rfl) hl.2.2 hr'

/-- **All rows are added**: from row `t` (503) to 598. -/
theorem sums_loop (V : SumEnv S rt σ T pool wp tb cell sc blocks ps m0 own p nL nT nR out pn rows m1 k)
    (cont : ∀ st', SumsAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p nL nT nR out rows m1 (nL * nR) st'.data → st'.pc = Host.addrOf (k + 598) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (u t : Nat) (c : MachineState), t + u + 1 = nL * nR → SumsAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p nL nT nR out rows m1 t c.data → reg c.data .r10 = out + BitVec.ofNat 64 (24 * t) → reg c.data .r8 = BitVec.ofNat 64 t →
      reg c.data .rbp = out + BitVec.ofNat 64 (24 * (nL * nR)) → c.pc = Host.addrOf (k + 503) → Reaches s0 c → Eventually (step1 Host.exe) R c := by
  obtain ⟨z1, z2, z3, z4⟩ := V.small
  intro u
  induction u with
  | zero | succ u ih =>
    intro t c ht h r10 r8 rbp hpc hr
    refine sums_row V (by omega) h r10 r8 hpc hr fun c1 h1 kr p1 hr1 ↦ ?_
    have r10' := (kr .r10 (by simp)).trans r10
    have r8' := (kr .r8 (by simp)).trans r8
    have rbp' := (kr .rbp (by simp)).trans rbp
    let g := ghosts m0 recFrame [out + BitVec.ofNat 64 (24 * t), BitVec.ofNat 64 t, out + BitVec.ofNat 64 (24 * (nL * nR))]
    have e24 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (out + BitVec.ofNat 64 (24 * t)) = out + BitVec.ofNat 64 (24 * (t + 1)) := by rw [addW, BitVec.add_comm, off_add]; rfl
    have hw : NoWrap out (24 * (nL * nR)) := (own_live h.ck V.inO).2.1
    -- The end is reached after the last row only.
    have cmp : t + 1 < nL * nR → out + BitVec.ofNat 64 (24 * (t + 1)) ≠ out + BitVec.ofNat 64 (24 * (nL * nR)) := fun hlt e ↦ by
      have e := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp e)
      rw [nat64 (by omega), nat64 (by omega)] at e
      omega
    -- What both leaves have.
    have key : ∀ {lf : Leaf} {c2 : MachineState}, lf.Holds (atSl.envAt k g c1.data) k c2 → (∀ {o f' : Nat} (lim : List (Nat × Nat × Nat)), lf.S.reg .rsp = some (.ptr 0 (o : Int)) → o + f' = recFrame + 8 → writesWithin lf.S lim = true →
          (∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨ (p.1 ≠ 0 ∧ ∀ b n, (atSl.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∃ b' ∈ ([] : List (BitVec 64 × Nat)), ∀ q, InRange b n q → InRange b'.1 b'.2 q)) →
          CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ' lines' own c2.data ∧ BdStay m0 recFrame ps (frOf lim) (own.filter (· ∉ ([] : List (BitVec 64 × Nat)))) c1.data.dmem c2.data.dmem ∧
            ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (atSl.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → c2.data.dmem.get? q = c1.data.dmem.get? q) →
        (lf.S.reg .rsp = some (.ptr 0 8) ∧ writesWithin lf.S [] = true) → reg c2.data .rbx = reg c1.data .rbx → reg c2.data .r12 = reg c1.data .r12 → reg c2.data .r13 = reg c1.data .r13 →
        SumsAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines' own p nL nT nR out rows m1 (t + 1) c2.data := fun {lf c2} _ K ⟨x1, x2⟩ e1 e2 e3 ↦ by
      obtain ⟨a1, a2, a3⟩ := K (o := 8) (f' := recFrame) [] x1 (by omega) x2 fun _ hq ↦ absurd hq List.not_mem_nil
      refine ⟨a1, h1.stay.trans (a2.weaken (fun b hb ↦ List.mem_filter.mpr ⟨(List.mem_filter.mp hb).1, decide_eq_true List.not_mem_nil⟩) rfl), h1.els.same fun _ hi ↦ a3 _ (h1.ck.own_stk V.home V.inP (inRange_lt' hi)) fun _ hq ↦ absurd hq List.not_mem_nil,
        e1.trans h1.rbx, e2.trans h1.r12, e3.trans h1.r13⟩
    refine ck_walk (rs := []) (g := g) V.home V.room V.args V.placed h1.ck (by decide) [] (fun _ hx ↦ absurd hx List.not_mem_nil) wSl (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) rfl (fun _ hx ↦ absurd hx List.not_mem_nil)
      List.Pairwise.nil p1 ?_ (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr1 ⟨fun c2 hl hr2 K ↦ ?_, fun c2 hl hr2 K ↦ ?_, trivial⟩
    · intro q hq
      simp only [atSl, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (show rspOf c1.data = _ from h1.ck.rsp).trans ((show fr m0 0 = _ by unfold fr; simp).symm.trans (fr_ptr (A := atSl) (g := g) (k := k) (d := c1.data) rfl 0).symm)
      exacts [r10', r8', rbp']
    · have e : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (out + BitVec.ofNat 64 (24 * t))) (out + BitVec.ofNat 64 (24 * (nL * nR))) = true := hl.2.1.1
      rw [e24] at e
      have hk := key hl K (by decide +kernel) (hl.1.regs .rbx (.reg .rbx) rfl) (hl.1.regs .r12 (.reg .r12) rfl) (hl.1.regs .r13 (.reg .r13) rfl)
      first
      | exact cont c2 (by rwa [show t + 1 = nL * nR by omega] at hk) hl.2.2 hr2
      | exact absurd ((ProverAsm.Whir.Rec.Weights.is_eq e).mpr rfl) (cmp (by omega))
    · have e : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (out + BitVec.ofNat 64 (24 * t))) (out + BitVec.ofNat 64 (24 * (nL * nR))) = false := hl.2.1.1
      rw [e24] at e
      have hk := key hl K (by decide +kernel) (hl.1.regs .rbx (.reg .rbx) rfl) (hl.1.regs .r12 (.reg .r12) rfl) (hl.1.regs .r13 (.reg .r13) rfl)
      first
      | exact ih (t + 1) c2 (by omega) hk ((hl.1.regs .r10 _ rfl).trans e24) ((hl.1.regs .r8 (.bin .add .W64 (.var 19) (.lit 1)) rfl).trans (add_nat _ _)) ((hl.1.regs .rbp (.var 20) rfl).trans rfl) hl.2.2 hr2
      | (rw [show t + 1 = nL * nR by omega] at e; exact absurd ((ProverAsm.Whir.Rec.Weights.is_eq e).mp rfl) Bool.false_ne_true)

end

end

#guard_axioms sums_row
#guard_axioms sums_loop

end ProverAsm.Whir.Rec.Zero
