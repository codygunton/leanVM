module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.AddArms
public import ProverAsm.Runtime.Bytes

/-!
# `leaf::push_terms`: the `Sum` arm and its loop

`PostI`: `PushTermsPost` with a handed-out buffer of positive capacity, the contract the proof uses for the
recursive calls (`SpecI`). A `Sum(cs)`'s children are at `p`, 32 bytes each (`SumAt`); the loop's head (160)
holds the terms and the constant after the first `j` children (`PHead`), with the child's address and the bytes
left; after a child (167) after `j + 1` (`PNext`).

`sum_step`: no children to `done`, else to the head. `head_step`: the recursive call on child `j`, its
precondition from the entry's (the child's inputs the parent's that were data memory at the entry). `next_step`:
to the head, or to `done` after the last child. `loop`: from the head to `done`, by induction on the children left.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord pushTerms)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)
open ProverAsm.Statement.TranscriptTier (NotOwned)
open ProverX64V3Clmul.Bus.LeafPushTerms (jumpTargets)
open ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm (ww_of_call ww_of_edge cmpv ncmpv)
open ProverAsm.Bus.X64.Coarsen (df_leaf)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- **`push_terms`' return as the proof has it**: `PushTermsPost`, a buffer handed out during the call of positive
capacity. -/
def PostI [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (c : Coord) (w : E) (pub : Nat)
    (ts : Array Term) (k : E) (tp : BitVec 64) (cap : Nat) (m m' : MachineData) : Prop :=
  ∃ σ' tp' cap', RtPost rt (stk S c) σ σ' (fun p ↦ InRange (reg m .rcx) 24 p ∨ InRange (reg m .r8) 24 p ∨
      InRange tp (48 * cap) p) m m' ∧ m'.df = false ∧
    (∀ b ∈ σ.live, b ≠ (tp, 48 * cap) → b ∈ σ'.live) ∧ NotOwned σ' [(reg m .rcx, 24), (reg m .r8, 24)] ∧
    TermsAt m'.dmem (reg m .rcx) tp' (pushTerms pub w c (ts, k)).1 ∧
    UsizeAt m'.dmem (reg m .rcx) cap' ∧ (cap' = 0 ∨ (tp', 48 * cap') ∈ σ'.live) ∧
    ((tp', cap') = (tp, cap) ∨ 0 < cap' ∧ Statement.Bus.X64.Owned (stk S c) σ σ' (InRange tp (48 * cap)) m m' tp'
      (48 * cap')) ∧
    BytesAt m'.dmem (reg m .r8) (pushTerms pub w c (ts, k)).2.toBytes

/-- `push_terms` meets `PostI` for the coordinate `c`. -/
def SpecI [Host] (rt : Runtime) (S : Nat) (c : Coord) : Prop :=
  ∀ σ w pub ts k tp cap inputs, SpecOrStop (Kraken.label! pushTermsLabel)
    (PushTermsPre rt S σ c w pub ts k tp cap inputs) (PostI rt S σ c w pub ts k tp cap)

/-- The terms and the constant after the first `j` children. -/
abbrev foldJ (pub : Nat) (w : E) (cs : List Coord) (j : Nat) (r : Array Term × E) : Array Term × E :=
  (cs.take j).foldl (fun st c => pushTerms pub w c st) r

/-- The children at `p`, read from the coordinate's words at `a`. -/
structure SumAt (d : DataMem) (a p : BitVec 64) (n : Nat) : Prop where
  ptr : UsizeAt d (off a 16) p.toNat
  len : UsizeAt d (off a 24) n
  nw : NoWrap p (32 * n)
  lt : 32 * n < 2 ^ 64

/-- At the loop's head, after `j` children. -/
def PHead [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (tp : BitVec 64) (cap : Nat) (pub : Nat)
    (w : E) (cs : List Coord) (r : Array Term × E) (p : BitVec 64) (j : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  j < cs.length ∧ g 21 = p + BitVec.ofNat 64 (32 * j) ∧ g 20 = BitVec.ofNat 64 (32 * (cs.length - j)) ∧
    Acc rt σ0 m0 tp cap (foldJ pub w cs j r) d

/-- After child `j`. -/
def PNext [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (tp : BitVec 64) (cap : Nat) (pub : Nat)
    (w : E) (cs : List Coord) (r : Array Term × E) (p : BitVec 64) (j : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  j < cs.length ∧ g 21 = p + BitVec.ofNat 64 (32 * (j + 1)) ∧ g 20 = BitVec.ofNat 64 (32 * (cs.length - j)) ∧
    Acc rt σ0 m0 tp cap (foldJ pub w cs (j + 1) r) d

theorem pairwise_replace {α : Type} {R : α → α → Prop} {l1 l2 : List α} {x y : α}
    (h : (l1 ++ x :: l2).Pairwise R) (h1 : ∀ z ∈ l1, R z y) (h2 : ∀ z ∈ l2, R y z) :
    (l1 ++ y :: l2).Pairwise R := by
  rw [List.pairwise_append, List.pairwise_cons] at h ⊢
  obtain ⟨p1, ⟨-, p2⟩, hc⟩ := h
  refine ⟨p1, ⟨h2, p2⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h1 a ha
  · exact hc a ha b (List.mem_cons_of_mem _ hb)

theorem and_self64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

theorem shl5 {n : Nat} (hn : 32 * n < 2 ^ 64) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5) =
    BitVec.ofNat 64 (32 * n) := by
  rw [shl64 _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  congr 1
  omega

theorem sub32 {x : Nat} (h1 : 32 ≤ x) (h2 : x < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x - 32) := by
  rw [add64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem foldJ_len (pub : Nat) (w : E) (cs : List Coord) (r : Array Term × E) :
    foldJ pub w cs cs.length r = pushTerms pub w (.sum cs) r := by
  rw [foldJ, List.take_length, pushTerms_sum]

section
variable [Host] {k : Nat} {rt : Runtime} {SS : Nat} {σ0 : RtState} {c : Coord} {w : E} {pub : Nat}
  {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop} {m0 : MachineData}

/-- The regions of a cut of the frame, `w` and the constant. -/
theorem loop_regions {A : Cut2} (hrs : A.rs = [(17, 120), (Reg64.rsi.idx, 24), (Reg64.r8.idx, 24)])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k m0 σ0 SS tp cap A P g st) :
    ∀ r b n, (A.envAt k g st.data).regions[r]? = some (b, n) →
      (r = 0 ∧ b = frB m0 ∧ n = 120) ∨ (r = 1 ∧ b = reg m0 .rsi ∧ n = 24) ∨ (r = 2 ∧ b = reg m0 .r8 ∧ n = 24) := by
  intro r b n hr
  have hr' : (A.rs[r]?).map (fun q => (g q.1, q.2)) = some (b, n) := by rw [← Cut.regions_get]; exact hr
  rw [hrs] at hr'
  match r, hr' with
  | 0, hr' =>
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr'
    exact .inl ⟨rfl, hr'.1 ▸ base17 hA, hr'.2.symm⟩
  | 1, hr' =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hr'
    exact .inr (.inl ⟨rfl, hr'.1 ▸ hA.fixed.regs .rsi, hr'.2.symm⟩)
  | 2, hr' =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hr'
    exact .inr (.inr ⟨rfl, hr'.1 ▸ hA.fixed.regs .r8, hr'.2.symm⟩)
  | r + 3, hr' => simp at hr'

namespace Facts
variable (h : Facts rt SS σ0 c w pub ts kc tp cap inputs m0)
include h

/-- The children of a `Sum`. -/
theorem sum_at {cs : List Coord} (hc : c = .sum cs) : ∃ p, SumAt m0.dmem (reg m0 .rdi) p cs.length ∧
    TCoordsAt m0.dmem p cs := by
  have hco := h.coord
  subst hc
  obtain ⟨-, p, ⟨cp, -, h16, h24, -, -, hp0, -⟩, hnw, hcs⟩ := hco
  rw [off_off] at h16 h24
  refine ⟨p, ⟨h16, h24, hnw, ?_⟩, hcs⟩
  have : p.toNat ≠ 0 := fun h0 => hp0 (BitVec.eq_of_toNat_eq (by simpa using h0))
  unfold NoWrap at hnw
  omega

/-- The regions of a loop cut are the frame or bytes the function only reads. -/
theorem loop_regOk {A : Cut2} (hrs : A.rs = [(17, 120), (Reg64.rsi.idx, 24), (Reg64.r8.idx, 24)])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k m0 σ0 SS tp cap A P g st) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      RegOk σ0 SS m0 (Xv m0 tp cap) 112 b n := fun r b n hr => by
  rcases loop_regions hrs hA r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr fun i hi => h.mine_w hi
  · exact .inr fun i hi => h.mine_k hi

/-- A loop cut writes the frame and the constant. -/
theorem loop_dirty (hS : 112 ≤ SS) {A : Cut2} (hrs : A.rs = [(17, 120), (Reg64.rsi.idx, 24), (Reg64.r8.idx, 24)])
    (hd : A.dirty = [(0, 0, 112), (2, 0, 24)]) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtP k m0 σ0 SS tp cap A P g st) :
    ∀ a, InLim (A.envAt k g st.data) A.dirty a → scratch m0 SS a ∨ InRange (reg m0 .r8) 24 a := fun a ha =>
  h.lim_cases hS hA (by rw [hrs]; rfl) (j := 2) (by rw [hrs]; rfl) (by rw [hd] at ha; exact ha)

/-! ## Into the loop -/

/-- **The `Sum(cs)` arm**: no children, to `done`; else to the loop's head with none done. -/
theorem sum_step (hp : Placed pcode k) (hS : 112 ≤ SS) {cs : List Coord} (hc : c = .sum cs) {q : BitVec 64}
    (hq : SumAt m0.dmem (reg m0 .rdi) q cs.length) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k m0 σ0 SS tp cap (armOf c) (fun _ d => Acc rt σ0 m0 tp cap (ts, kc) d) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', AtP k m0 σ0 SS tp cap done
      (fun _ d => Acc rt σ0 m0 tp cap (pushTerms pub w c (ts, kc)) d) g' st') ∨
      ∃ g', AtP k m0 σ0 SS tp cap sumHead (PHead rt σ0 m0 tp cap pub w cs (ts, kc) q 0) g' st') st := by
  subst hc
  change AtP k m0 σ0 SS tp cap (arm 154 (csize (.sum cs))) _ g st at hA
  have hl24 := h.arm_usize hS hA (o := 24) (by simp only [csize]; omega) hq.len
  have hl16 := (h.arm_usize hS hA (o := 16) (by simp only [csize]; omega) hq.ptr).trans (ofNat_toNat64 _)
  have hlen : (Sym.bin .and .W64 (.load 4 24 8) (.load 4 24 8)).eval
      ((arm 154 (csize (.sum cs))).envAt k g st.data) = BitVec.ofNat 64 cs.length := by
    show BinOp.apply .and .W64 (((arm 154 (csize (.sum cs))).envAt k g st.data).load 4 24 8)
      (((arm 154 (csize (.sum cs))).envAt k g st.data).load 4 24 8) = _
    rw [hl24, and_self64]
  have hlt : cs.length < 2 ^ 64 := hq.len.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wSum ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · have h0 := cmpv hcd.1 hlen rfl hlt (by decide)
    simp only [decide_eq_true_eq] at h0
    have hnil : cs = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    have hso : SameOutside st.data.dmem st'.data.dmem (scratch m0 SS) :=
      (hm.sameOutside_within hA.wf (ww_of_edge sum_done)).mono fun a ⟨q, hq, _⟩ => by cases hq
    exact .done _ (.inl ⟨_, hA.next (B := done) hm hpc sum_done (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) sum_cov_done h)) fun h => h.elim)
      (h.acc_frame hA.p hso (hm.kept_ro hA.wf) ((df_leaf hm).trans hA.p.1))⟩)
  · have h0 := cmpv hcd.1 hlen rfl hlt (by decide)
    simp only [decide_eq_false_iff_not] at h0
    have hso : SameOutside st.data.dmem st'.data.dmem (scratch m0 SS) :=
      (hm.sameOutside_within hA.wf (ww_of_edge sum_head)).mono fun a ⟨q, hq, _⟩ => by cases hq
    refine .done _ (.inr ⟨_, hA.next (B := sumHead) hm hpc sum_head (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) sum_cov_head h)) fun h => h.elim)
      ⟨by omega, ?_, ?_, h.acc_frame hA.p hso (hm.kept_ro hA.wf) ((df_leaf hm).trans hA.p.1)⟩⟩)
    · show ((arm 154 (csize (.sum cs))).envAt k g st.data).load 4 16 8 = _
      rw [hl16]; simp
    · show BinOp.apply .shl .W64 (((arm 154 (csize (.sum cs))).envAt k g st.data).load 4 24 8)
        (BitVec.ofNat 64 5) = _
      rw [hl24, shl5 hq.lt, Nat.sub_zero]

/-! ## The loop -/

/-- **Bytes the function only reads, at a loop cut**, after a leaf writing only the frame: the entry's, but the
constant's. -/
theorem loop_keep (hS : 112 ≤ SS) {A : Cut2} (hrs : A.rs = [(17, 120), (Reg64.rsi.idx, 24), (Reg64.r8.idx, 24)])
    (hd : A.dirty = [(0, 0, 112), (2, 0, 24)]) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtP k m0 σ0 SS tp cap A P g st) {d : MachineData}
    (hso : SameOutside st.data.dmem d.dmem (scratch m0 SS)) {a : BitVec 64}
    (hm : MineF σ0 SS m0 (Xv m0 tp cap) a) (hk : ¬InRange (reg m0 .r8) 24 a) : d.dmem.get? a = m0.dmem.get? a :=
  (hso a fun hs => hm.2.2.1 (scratch_ret hs)).trans (h.keep_at hA (h.loop_dirty hS hrs hd hA) hm hk)

/-- A range of bytes the function only reads, none the constant's, is the entry's. -/
theorem loop_keepR (hS : 112 ≤ SS) {A : Cut2} (hrs : A.rs = [(17, 120), (Reg64.rsi.idx, 24), (Reg64.r8.idx, 24)])
    (hd : A.dirty = [(0, 0, 112), (2, 0, 24)]) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtP k m0 σ0 SS tp cap A P g st) {d : MachineData}
    (hso : SameOutside st.data.dmem d.dmem (scratch m0 SS)) {b : BitVec 64} {n : Nat}
    (hm : ∀ i < n, MineF σ0 SS m0 (Xv m0 tp cap) (b + BitVec.ofNat 64 i)) (hK : Apart b n (reg m0 .r8) 24)
    (hnw : NoWrap b n) : ∀ i < n, d.dmem.get? (b + BitVec.ofNat 64 i) = m0.dmem.get? (b + BitVec.ofNat 64 i) :=
  fun i hi => h.loop_keep hS hrs hd hA hso (hm i hi) fun hr => by
    obtain ⟨-, -, ⟨⟨hnK, -⟩, -⟩, -⟩ := h.reg_parts
    exact Apart.not_inRange hK hnw hnK hi hr

/-- A byte of `X` or none the function only reads is not a byte of a buffer. -/
theorem mine_not_src {a : BitVec 64} (hm : MineF σ0 SS m0 (Xv m0 tp cap) a) : ¬Src σ0 m0 tp cap a :=
  fun hs => Facts.src_not_mine hs hm

/-- **The recursive call's precondition** at the leaf `st1` of the head, `Sc` the child's stack. -/
theorem child_pre (hS : 112 ≤ SS) {cs : List Coord} (hc : c = .sum cs) {q : BitVec 64}
    (hq : SumAt m0.dmem (reg m0 .rdi) q cs.length) {j : Nat} (hj : j < cs.length) {r r0 : Array Term × E}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k m0 σ0 SS tp cap sumHead (PHead rt σ0 m0 tp cap pub w cs r0 q j) g st) {d1 : MachineData}
    (hso : SameOutside st.data.dmem d1.dmem (scratch m0 SS)) (hk01 : Kept st.data.dmem d1.dmem)
    (hdf : d1.df = false) (hrsp : rspOf d1 = frB m0) (hrdi : reg d1 .rdi = q + BitVec.ofNat 64 (32 * j))
    (hrsi : reg d1 .rsi = reg m0 .rsi) (hrdx : reg d1 .rdx = reg m0 .rdx) (hrcx : reg d1 .rcx = reg m0 .rcx)
    (hr8 : reg d1 .r8 = reg m0 .r8) {Sp : Nat} (hSc : stk Sp cs[j] + 112 ≤ SS)
    {σ : RtState} (hσ : RtIn rt σ0 m0 (Xv m0 tp cap) σ d1) {tp' : BitVec 64} {cap' : Nat}
    (hB : Buf σ0 m0 tp cap σ d1 tp' cap' r.1) (hno : NotOwned σ [(reg m0 .rcx, 24), (reg m0 .r8, 24)])
    (hK : BytesAt d1.dmem (reg m0 .r8) r.2.toBytes) :
    PushTermsPre rt Sp σ cs[j] w pub r.1 r.2 tp' cap'
      (fun a => inputs a ∧ (m0.dmem.get? a).isSome) d1 := by
  have hk1 : Kept m0.dmem d1.dmem := hA.kept.trans hk01
  have hkeep : ∀ {a : BitVec 64}, MineF σ0 SS m0 (Xv m0 tp cap) a → ¬InRange (reg m0 .r8) 24 a →
      d1.dmem.get? a = m0.dmem.get? a := fun hm hk => h.loop_keep hS rfl rfl hA hso hm hk
  obtain ⟨hS0, hS1⟩ := h.stack
  have hcl := h.cl
  subst hc
  -- the child in any memory that agrees on the entry's mapped inputs
  have hchild : ∀ d : DataMem, (∀ a, inputs a → (m0.dmem.get? a).isSome → d.get? a = m0.dmem.get? a) →
      TCoordAt d (q + BitVec.ofNat 64 (32 * j)) cs[j] := fun d hd => TCoordAt.child hcl hq.ptr hd hj
  have hin : ∀ a, inputs a → (m0.dmem.get? a).isSome → d1.dmem.get? a = m0.dmem.get? a := fun a ha hm =>
    hkeep (h.mine_input ha hm) (h.inp a ha).2.2.2.1
  have hnwq : (q + BitVec.ofNat 64 (32 * j)).toNat = q.toNat + 32 * j := by
    have := hq.nw; unfold NoWrap at this
    exact toNat_add_ofNat _ _ (by omega)
  obtain ⟨⟨hoV, -⟩, ⟨hoW, hnW⟩, ⟨hoK, -⟩, -, ⟨hoN, hnN⟩, ⟨hoJ, hnJ⟩, hVW, hVK, hVT, hVN, hVJ, hWK, hWT, hKT,
    hKN, hKJ, hTN, hTJ⟩ := h.reg_parts
  have hmV : ∀ i < 24, ¬Src σ0 m0 tp cap (reg m0 .rcx + BitVec.ofNat 64 i) := fun i hi hs =>
    h.src_not_vec hs (ProverAsm.Commit.X64.inRange_add _ hi)
  have hoff : ∀ {b : BitVec 64} {n : Nat}, OffStack m0 SS b n → OffStack d1 (stk Sp cs[j]) b n := fun ho =>
    h.callee_off hS hSc hrsp ho
  have hTp := h.buf_off hS hSc hrsp hσ hB
  have hap : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → 0 < n → (∀ i < n, ¬Src σ0 m0 tp cap (b + BitVec.ofNat 64 i)) →
      Apart b n tp (48 * cap) → Apart b n tp' (48 * cap') := fun hnw hn hs hb => h.buf_apart hσ hB hnw hn hs hb
  refine ⟨hdf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact callee_rtPre h.rt h.x_off hSc hrsp hk1 hσ
  · rw [hrdi]; exact hchild _ hin
  · rw [hrdi]; unfold NoWrap; have := hq.nw; unfold NoWrap at this; rw [hnwq]; omega
  · intro d hd
    rw [hrdi]
    exact hchild d fun a ha hm => (hd a ⟨ha, hm⟩).trans (hin a ha hm)
  · rw [hrsi]
    intro i hi
    rw [eBytes_length] at hi
    rw [hkeep (h.mine_w hi) fun hr => Apart.not_inRange hWK hoW.1 hoK.1 hi hr]
    exact h.hw i (by rw [eBytes_length]; exact hi)
  · rw [hrdx]; exact h.hpub
  · intro s hs
    exact h.pubs s (publics_sub (List.getElem_mem hj) hs)
  · rw [hrcx]; exact hB.1
  · rw [hrcx]; exact hB.2.1
  · exact hB.2.2.1
  · rw [hr8]; exact hK
  · refine ⟨fun i hi => ?_, h.tab.2⟩
    have hi' : i < 16 := by simpa [pushTermsTable, Statement.Bus.reduceNibbles] using hi
    exact (hkeep (h.mine_nib hi') fun hr => Apart.not_inRange hKN.symm hoN.1 hoK.1 hi' hr).trans (h.tab.1 i hi)
  · intro j' hj'
    obtain ⟨v, hv, he⟩ := h.jt j' hj'
    refine ⟨v, ProverAsm.Runtime.WordAt.of_agree hv fun i hi => ?_, he⟩
    have hjl : j' < 7 := by simpa [pushTermsArms] using hj'
    have := hkeep (h.mine_jt (i := 4 * j' + i) (by omega)) fun hr =>
      Apart.not_inRange hKJ.symm hoJ.1 hoK.1 (show 4 * j' + i < 28 by omega) hr
    rw [addr_add]
    exact this
  · rw [hrcx, hrsi, hr8]
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [pushTermsRodata, jumpTableRegion, pushTermsTable, pushTermsJT, pushTermsArms, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false, List.length_cons, List.length_nil] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hoff hoV, fun i hi => hno _ ⟨_, List.mem_cons_self, ProverAsm.Commit.X64.inRange_add _ hi⟩,
          (h.regs.1 (reg m0 .rcx, 24) (by simp)).2.2⟩
      · exact ⟨hoff hoW, fun i hi => hσ.not_mine (h.mine_w hi), (h.regs.1 (reg m0 .rsi, 24) (by simp)).2.2⟩
      · exact ⟨hoff hoK, fun i hi => hno _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
          ProverAsm.Commit.X64.inRange_add _ hi⟩, (h.regs.1 (reg m0 .r8, 24) (by simp)).2.2⟩
      · exact ⟨hTp, fun i hi => h.buf_not_own hσ hB hi, h.buf_got hσ hB⟩
      · exact ⟨hoff hoN, fun i hi => hσ.not_mine (h.mine_nib hi),
          (h.regs.1 (nibA, 16) (by simp [pushTermsRodata, pushTermsTable])).2.2⟩
      · exact ⟨hoff hoJ, fun i hi => hσ.not_mine (h.mine_jt hi),
          (h.regs.1 (jtA, 28) (by simp [pushTermsRodata, jumpTableRegion, pushTermsJT, pushTermsArms])).2.2⟩
    · have hpw := h.regs.2
      simp only [pushTermsRodata, jumpTableRegion, pushTermsTable, pushTermsJT, pushTermsArms, List.cons_append,
        List.nil_append, List.length_cons, List.length_nil] at hpw ⊢
      refine pairwise_replace (l1 := [(reg m0 .rcx, 24), (reg m0 .rsi, 24), (reg m0 .r8, 24)])
        (l2 := [(nibA, 16), (jtA, 4 * 7)]) hpw (fun z hz => ?_) (fun z hz => ?_)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact hap hoV.1 (by simp) hmV hVT
        · exact hap hoW.1 (by simp) (fun i hi => h.mine_not_src (h.mine_w hi)) hWT
        · exact hap hoK.1 (by simp) (fun i hi => h.mine_not_src (h.mine_k hi)) hKT
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ProverAsm.Commit.X64.Apart.symm
            (hap hoN.1 (by simp) (fun i hi => h.mine_not_src (h.mine_nib hi)) hTN.symm)
        · exact ProverAsm.Commit.X64.Apart.symm
            (hap hoJ.1 (by simp) (fun i hi => h.mine_not_src (h.mine_jt hi)) hTJ.symm)
  · rintro a ⟨ha, hm⟩
    have hM := h.mine_input ha hm
    obtain ⟨-, -, hV, hK8, -⟩ := h.inp a ha
    refine ⟨hσ.not_mine hM, fun hs => ?_, by rw [hrcx]; exact hV, by rw [hr8]; exact hK8, fun ht => ?_⟩
    · exact hM.2.2.1 (callee_stack h.rt hSc hrsp hs).1
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ht
      exact h.mine_not_src hM (hB.2.2.2.2.1 i hi)

omit h in
/-- The base of a register's region at a loop cut. -/
theorem loop_base {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap A P g st) {j : Nat} {r : Reg64} {n : Nat}
    (hrs : A.rs[j]? = some (r.idx, n)) : (A.envAt k g st.data).base j + BitVec.ofInt 64 0 = reg m0 r := by
  rw [Env.base_eq (reg_region hA hrs)]; exact BitVec.add_zero _

/-- **The recursive call on child `j`**, to the cut after it. -/
theorem head_step (hp : Placed pcode k) (hS : 112 ≤ SS) {cs : List Coord} (hc : c = .sum cs) {q : BitVec 64}
    (hq : SumAt m0.dmem (reg m0 .rdi) q cs.length) {j : Nat} {r : Array Term × E} {Sp : Nat}
    (hrec : ∀ i (hi : i < cs.length), SpecI rt Sp cs[i]) (hSc : ∀ i (hi : i < cs.length), stk Sp cs[i] + 112 ≤ SS)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k m0 σ0 SS tp cap sumHead (PHead rt σ0 m0 tp cap pub w cs r q j) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', AtP k m0 σ0 SS tp cap sumNext
      (PNext rt σ0 m0 tp cap pub w cs r q j) g' st') ∨ AtStop st') st := by
  obtain ⟨hj, e21, e20, hacc⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wHead ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E := sumHead.envAt k g st.data with hE
  obtain ⟨hrsp0, hrdi0, hrsi0, hrdx0, hrcx0, hr80⟩ := head_regs
  have hk01 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk01
  have hdf1 : st1.data.df = false := (df_leaf hm).trans hacc.1
  have hso : SameOutside st.data.dmem st1.data.dmem (scratch m0 SS) :=
    (hm.sameOutside_within hA.wf (ww_of_call head_next)).mono fun a ha =>
      inLim_scratch h.rt hS hA rfl (l := [(0, 0, 8)]) (by decide) ha
  obtain ⟨-, σ, tp', cap', hσ, hB, hno, hK⟩ := h.acc_frame hacc hso hk01 hdf1
  have hrsp : rspOf st1.data = frB m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp0]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (show E.regions[0]? = some (g 17, 120) from rfl), base17 hA]; exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = q + BitVec.ofNat 64 (32 * j) := (hm.regs .rdi _ hrdi0).trans e21
  have hrsi : reg st1.data .rsi = reg m0 .rsi := (hm.regs .rsi _ hrsi0).trans (loop_base hA (j := 1) rfl)
  have hr8 : reg st1.data .r8 = reg m0 .r8 := (hm.regs .r8 _ hr80).trans (loop_base hA (j := 2) rfl)
  have hrdx : reg st1.data .rdx = reg m0 .rdx := (hm.regs .rdx _ hrdx0).trans (hA.fixed.regs .rdx)
  have hrcx : reg st1.data .rcx = reg m0 .rcx := (hm.regs .rcx _ hrcx0).trans (hA.fixed.regs .rcx)
  have hpre := h.child_pre hS hc hq hj hA hso hk01 hdf1 hrsp hrdi hrsi hrdx hrcx hr8 (hSc j hj) hσ hB hno hK
  have hsrc := hB.2.2.2.2.1
  have hb2 : E.regions[2]? = some (reg m0 .r8, 24) := reg_region hA (j := 2) (r := .r8) rfl
  obtain ⟨-, -, ⟨⟨hnK, -⟩, -⟩, -⟩ := h.reg_parts
  refine Eventually.mono (At2.callS (Stp := AtStop) (B := sumNext) (H' := fun _ _ => False)
      (P' := PNext rt σ0 m0 tp cap pub w cs r q j) hA hm hpc (hrec j hj σ w pub (foldJ pub w cs j r).1 (foldJ pub w cs j r).2 tp' cap' _) hpre rfl
      (σ := σHN) (res := []) (resM := []) (p := 3) (lim := [(0, 0, 8)]) (clim := [(2, 0, 24)]) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data (stk Sp cs[j]) a ∨
        (InRange (reg m0 .rcx) 24 a ∨ InRange tp' (48 * cap') a) ∨ (st1.data.dmem.get? a).isNone)
      head_next ?_) fun st2 h => h.elim (fun h => .inl ⟨_, h⟩) .inr
  intro st2 hpost
  obtain ⟨σ2, tp2, cap2, hrp, hdf2, hlive, hno2, hT2, hU2, hl2, hown, hK2⟩ := hpost
  simp only [hrcx, hr8] at hrp hno2 hT2 hU2 hK2
  refine ⟨h.call_eff hA (h.loop_regOk rfl hA) hσ hsrc hk1 hk01 hrsp (hSc j hj)
      (fun a ha => ha.elim .inl fun h => h.elim (fun h => .inr (.inr (inLim_of_inRange hb2 hnK h))) fun h =>
        .inr (.inl h)) hrp,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) head_cov h)) fun h => h.elim,
    hj, ?_, e20, ?_⟩
  · show BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 32) = _
    rw [add64, e21, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * j + 32 = 32 * (j + 1) by omega]
  · obtain ⟨hσ2, hB2⟩ := h.buf_after hk1 hσ hB hno hrp (fun a ha => ha.elim .inl fun h => h.elim (fun h => .inr (.inr h)) fun h =>
      .inr (.inl h)) hlive hno2 hT2 hU2 hl2 hown
    have hf : foldJ pub w cs (j + 1) r = pushTerms pub w cs[j] (foldJ pub w cs j r) := foldl_take_succ pub w cs r hj
    rw [hf]
    exact ⟨hdf2, σ2, tp2, cap2, hσ2, hB2, hno2, hK2⟩

/-- **After child `j`**: to the head with the next, or to `done` after the last. -/
theorem next_step (hp : Placed pcode k) {cs : List Coord} {q : BitVec 64}
    (hq : SumAt m0.dmem (reg m0 .rdi) q cs.length) {j : Nat} {r : Array Term × E} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap sumNext (PNext rt σ0 m0 tp cap pub w cs r q j) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', AtP k m0 σ0 SS tp cap done
      (fun _ d => Acc rt σ0 m0 tp cap (pushTerms pub w (.sum cs) r) d) g' st') ∨
      ∃ g', AtP k m0 σ0 SS tp cap sumHead (PHead rt σ0 m0 tp cap pub w cs r q (j + 1)) g' st') st := by
  obtain ⟨hj, e21, e20, hacc⟩ := hA.p
  have hlt := hq.lt
  have hx : (Sym.bin .add .W64 (.lit 18446744073709551584) (.var 20)).eval (sumNext.envAt k g st.data) =
      BitVec.ofNat 64 (32 * (cs.length - j) - 32) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g 20) = _
    rw [e20, sub32 (by omega) (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wNext ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · have h0 := ncmpv hcd.1 hx rfl (by omega) (by decide)
    simp only [Bool.not_true, decide_eq_false_iff_not] at h0
    have hso : SameOutside st.data.dmem st'.data.dmem (scratch m0 SS) :=
      (hm.sameOutside_within hA.wf (ww_of_edge next_head)).mono fun a ⟨q, hq, _⟩ => by cases hq
    refine .done _ (.inr ⟨_, hA.next (B := sumHead) hm hpc next_head (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) next_cov_head h)) fun h => h.elim)
      ⟨by omega, e21, ?_, h.acc_frame hacc hso (hm.kept_ro hA.wf) ((df_leaf hm).trans hacc.1)⟩⟩)
    exact hx.trans (by congr 1; omega)
  · have h0 := ncmpv hcd.1 hx rfl (by omega) (by decide)
    simp only [Bool.not_false, decide_eq_true_eq] at h0
    have hjl : j + 1 = cs.length := by omega
    have hso : SameOutside st.data.dmem st'.data.dmem (scratch m0 SS) :=
      (hm.sameOutside_within hA.wf (ww_of_edge next_done)).mono fun a ⟨q, hq, _⟩ => by cases hq
    have hP := h.acc_frame hacc hso (hm.kept_ro hA.wf) ((df_leaf hm).trans hacc.1)
    rw [hjl, foldJ_len] at hP
    exact .done _ (.inl ⟨_, hA.next (B := done) hm hpc next_done (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) next_cov_done h)) fun h => h.elim)
      hP⟩)

/-- **The loop**: from the head after `j` children to `done` after all. -/
theorem loop (hp : Placed pcode k) (hS : 112 ≤ SS) {cs : List Coord} (hc : c = .sum cs) {q : BitVec 64}
    (hq : SumAt m0.dmem (reg m0 .rdi) q cs.length) {r : Array Term × E} {Sp : Nat}
    (hrec : ∀ i (hi : i < cs.length), SpecI rt Sp cs[i]) (hSc : ∀ i (hi : i < cs.length), stk Sp cs[i] + 112 ≤ SS) :
    ∀ n j g st, cs.length - j = n → AtP k m0 σ0 SS tp cap sumHead (PHead rt σ0 m0 tp cap pub w cs r q j) g st →
      Eventually (step1 Host.exe) (fun st' => (∃ g', AtP k m0 σ0 SS tp cap done
        (fun _ d => Acc rt σ0 m0 tp cap (pushTerms pub w (.sum cs) r) d) g' st') ∨ AtStop st') st := by
  intro n
  induction n with
  | zero => intro j g st hn hA; have := hA.p.1; omega
  | succ n ih =>
    intro j g st hn hA
    refine Eventually.bind (h.head_step hp hS hc hq hrec hSc hA) fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1⟩ | h1
    · refine Eventually.bind (h.next_step hp hq hA1) fun st2 h2 => ?_
      rcases h2 with h2 | ⟨g2, hA2⟩
      · exact .done _ (.inl h2)
      · exact ih (j + 1) g2 st2 (by omega) hA2
    · exact .done _ (.inr h1)

end Facts

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
