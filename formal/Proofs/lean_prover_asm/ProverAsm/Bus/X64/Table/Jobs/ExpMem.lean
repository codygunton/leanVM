module

public import ProverAsm.Bus.X64.Table.Jobs.ExpFront
public import ProverAsm.Bus.X64.Table.Jobs.FoldMem
import ProverAsm.Commit.X64.Twiddle
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: its memory as the code meets it

`ExpandJob.Sees` is a stretch of a claim's code that may read the job's objects, as they are at the dispatch's start, and its own bytes. From it: what the front finds (`ex_fx`), what the head of a
task finds (`ex_xd`), the columns (`ex_col`), what `entries` reads (`ex_ent`), and a task's blocks (`ex_bc`). `ExpandJob.Els` names the words of the coefficients and of `eqr`.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Exp
open ProverAsm.Bus.X64.Table.Ent (EntG TermAt Coefs)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb coef half)

@[expose] public section

/-- **A stretch of claim `c`'s code sees the job**: it may read the job's objects, which are as in `e`, the thread's number at `tb` and the GOT slots, and the claim's bytes are its own. -/
structure ExpandJob.Sees [Host] (y : ExpandJob) (e : DataMem) (tb : BitVec 64) (c : Claim) (x : Cx) : Prop where
  rd : ∀ q, InRegions y.objs q ∨ Num tb q ∨ HeapGot q → x.R q
  own : ∀ q, y.W c q → x.O q
  mem : ∀ q, InRegions y.objs q → x.m0.dmem.get? q = e.get? q
  num : WordAt x.m0.dmem (tb + addrOf workerIdDtpoffLabel) 8 c.worker
  numWrap : NoWrap (tb + addrOf workerIdDtpoffLabel) 8
  got : ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → WordAt x.m0.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8
  claim : ClaimOf y.T (taskCount y.blocks taskBlocks) c
  stk : 1928 ≤ x.S

/-- Column `c`'s words. -/
def ExpandJob.cw (y : ExpandJob) (c r : Nat) : BitVec 64 := ((y.cols.getD c []).getD r 0).lane.toBitVec

/-- The dispatch's start in the field's words: the coefficients `lw`, `rw` and `eqr`'s elements `eF`. -/
structure ExpandJob.Els (y : ExpandJob) (e : DataMem) (lw : Nat → Nat → F192) (rw : Nat → Nat → Nat → F192) (eF : Nat → F192) : Prop where
  lin : ∀ i < y.s.lin.length, VecW e (off y.linP (256 * i + 64)) (lw i) ∧ ∀ l < 8, (lw i l).toE = (y.s.lin.getD i default).2
  right : ∀ g < y.s.groups.length, ∀ i < (y.s.groups.getD g default).2.length, VecW e (off (y.rightP g) (256 * i + 64)) (rw g i) ∧
    ∀ l < 8, (rw g i l).toE = ((y.s.groups.getD g default).2.getD i default).2
  e : ∀ i (hi : i < y.eqr.length), (∀ c < 3, WAt e y.eqrP (24 * i + 8 * c) (limb (eF i) c)) ∧ (eF i).toE = y.eqr[i]

/-- The job's words for the front of worker `w`'s claims, whose thread's block is at `tb`. -/
def ExpandJob.fx [Kraken.Labels] (y : ExpandJob) (tb : BitVec 64) (w : Nat) : Fx where
  data := y.data
  view := y.view
  run := y.run
  isc := y.isc
  zeroA := y.zeroA
  nA := y.nA
  mrc := y.mrc
  slots := y.slots
  num := tb + addrOf workerIdDtpoffLabel
  sl := y.slot w
  T := y.T
  wk := w
  n := y.n

def ExpandJob.xd (y : ExpandJob) : Xd where
  mrc := y.mrc
  fcl := y.fcl
  vw := y.chunks
  bA := y.blocksA
  form := y.form
  nA := y.nB
  colsP := y.colsP
  hA := y.halfA
  wA := y.widthA
  ent := y.ent
  eP := y.eqrP
  usedP := y.usedP
  b j := y.vec (j * y.side)
  w := y.s.width
  blocks := y.blocks
  n := y.n
  half := y.half
  el := y.eqr.length
  used := y.s.used

def ExpandJob.eg (y : ExpandJob) (lw : Nat → Nat → F192) (rw : Nat → Nat → Nat → F192) : EntG where
  ent := y.ent
  form := y.form
  linV := y.linV
  rightsV := y.rightsV
  linP := y.linP
  groupsP := y.groupsP
  rightsP := y.rightsP
  rightP := y.rightP
  vals := 0
  out := 0
  n := y.n
  s := y.s
  kw _ _ := 0
  lw := lw
  rw := rw

/-- The tasks of worker `w`'s claims, the scratch at `p`. -/
def ExpandJob.tx (y : ExpandJob) (lw : Nat → Nat → F192) (rw : Nat → Nat → Nat → F192) (eF : Nat → F192) (p : BitVec 64) (w : Nat) : Tx where
  h := y.xd
  y := y.eg lw rw
  p := p
  sl := y.slot w
  cw := y.cw
  fq := eF

end

public section

theorem tx_ok (y : ExpandJob) (lw : Nat → Nat → F192) (rw : Nat → Nat → Nat → F192) (eF : Nat → F192) (p : BitVec 64) (w : Nat) : (y.tx lw rw eF p w).Ok := ⟨rfl, rfl, rfl, rfl⟩

theorem wAt_wordBytes {d : DataMem} {a : BitVec 64} {w : UInt64} (h : BytesAt d a (LeanVM.Protocol.KeccakHash.wordBytes w)) : WAt d a 0 w.toBitVec := fun t ht ↦ by
  rw [Nat.zero_add, h t ht]
  refine congrArg some (UInt8.toNat_inj.mp ?_)
  interval_cases t <;> simp [Sym.byteOf, LeanVM.Protocol.KeccakHash.wordBytes, Nat.shiftRight_eq_div_pow]

theorem wAt_usize {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : WAt d a 0 (BitVec.ofNat 64 n) := wAt_wordBytes h.2

theorem ExpandJob.In.els [Kraken.Labels] {y : ExpandJob} {e : DataMem} (hi : y.In e) : ∃ lw rw eF, y.Els e lw rw eF := by
  have get : ∀ {α : Type} [Inhabited α] (L : List α) (i : Nat) (h : i < L.length), L.getD i default = L[i] := fun L i h ↦ by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have form : ∀ {p : BitVec 64} {L : Lin}, SplatsAt e p L → ∃ f : Nat → Nat → F192, ∀ i < L.length, VecW e (off p (256 * i + 64)) (f i) ∧ ∀ l < 8, (f i l).toE = (L.getD i default).2 := fun {p L} h ↦ by
    have h1 : ∀ i, ∃ f, i < L.length → VecW e (off p (256 * i + 64)) f ∧ ∀ l < 8, (f l).toE = (L.getD i default).2 := fun i ↦ by
      by_cases hi : i < L.length
      · obtain ⟨f, hf⟩ := x8At_iff.1 (h i hi).2
        exact ⟨f, fun _ ↦ by rw [get L i hi]; exact hf⟩
      · exact ⟨fun _ ↦ ⟨0, 0, 0⟩, fun h ↦ absurd h hi⟩
    choose f hf using h1
    exact ⟨f, hf⟩
  obtain ⟨lw, hl⟩ := form hi.lin
  have h2 : ∀ g, ∃ f : Nat → Nat → F192, g < y.s.groups.length → ∀ i < (y.s.groups.getD g default).2.length, VecW e (off (y.rightP g) (256 * i + 64)) (f i) ∧ ∀ l < 8, (f i l).toE = ((y.s.groups.getD g default).2.getD i default).2 := fun g ↦ by
    by_cases hg : g < y.s.groups.length
    · obtain ⟨f, hf⟩ := form (hi.rights g hg).1
      exact ⟨f, fun _ ↦ by rw [get _ g hg]; exact hf⟩
    · exact ⟨fun _ _ ↦ ⟨0, 0, 0⟩, fun h ↦ absurd h hg⟩
  choose rw hr using h2
  obtain ⟨eF, he⟩ := esAt_limbs hi.eqr
  exact ⟨lw, rw, eF, hl, hr, he⟩

/-! ## The objects -/

/-- Two words for each element of a list. -/
theorem pairs_get {α : Type} (g h : α × Nat → Nat) : ∀ (L : List α) (k i : Nat) (hi : i < L.length),
    ((L.zipIdx k).flatMap fun c ↦ [g c, h c])[2 * i]? = some (g (L[i], k + i)) ∧ ((L.zipIdx k).flatMap fun c ↦ [g c, h c])[2 * i + 1]? = some (h (L[i], k + i))
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: L, k, 0, _ => ⟨rfl, rfl⟩
  | a :: L, k, i + 1, hi => by
    have := pairs_get g h L (k + 1) i (Nat.lt_of_succ_lt_succ hi)
    rw [show k + 1 + i = k + (i + 1) by omega] at this
    exact this

theorem pairs_len {α : Type} (g h : α × Nat → Nat) : ∀ (L : List α) (k : Nat), ((L.zipIdx k).flatMap fun c ↦ [g c, h c]).length = 2 * L.length
  | [], _ => rfl
  | a :: L, k => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, pairs_len g h L (k + 1)]
    simp only [List.length_cons, List.length_nil]
    omega

theorem getD_get {α : Type} {L : List α} {i : Nat} (d : α) (h : i < L.length) : L.getD i d = L[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

section
variable [Kraken.Labels] {y : ExpandJob}

theorem ExpandJob.mem_chain {r : BitVec 64 × List Nat} (h : r ∈ y.chain) : (r.1, 8 * r.2.length) ∈ y.objs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨r, h, rfl⟩))))

theorem ExpandJob.mem_four {r : BitVec 64 × Nat} (h : r ∈ [(y.zeroA, 64), (y.eqrP, 24 * y.eqr.length), (y.linP, 256 * y.s.lin.length), workerIdx]) : r ∈ y.objs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

theorem ExpandJob.mem_col {c : Nat} (h : c < y.cols.length) : (y.colP c, 8 * y.cols[c].length) ∈ y.objs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨(y.cols[c], c), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem h), rfl⟩)))

theorem ExpandJob.mem_right {g : Nat} (h : g < y.s.groups.length) : (y.rightP g, 256 * (y.s.groups.getD g default).2.length) ∈ y.objs := by
  rw [getD_get _ h]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨(y.s.groups[g], g), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem h), rfl⟩))

theorem ExpandJob.mem_table {t : Label × List UInt8} (h : t ∈ ExpandJob.tables) : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ y.objs :=
  List.mem_append_right _ (List.mem_map.2 ⟨t, h, rfl⟩)

omit [Kraken.Labels] in
/-- The chain's words of group `g`. -/
theorem ExpandJob.mem_group {g : Nat} (h : g < y.s.groups.length) : (off y.groupsP (32 * g), [(y.s.groups.getD g default).1]) ∈ y.chain ∧
    (off y.rightsP (24 * g + 8), [(y.rightP g).toNat, (y.s.groups.getD g default).2.length]) ∈ y.chain := by
  rw [getD_get _ h]
  have hm : (y.s.groups[g], g) ∈ y.s.groups.zipIdx := List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem h)
  exact ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, List.mem_cons_self⟩), List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩

end

section
variable [Host] {y : ExpandJob} {J : BitVec 64 → Prop} {e : DataMem} {tb : BitVec 64} {c : Claim} {x : Cx} {lw : Nat → Nat → F192} {rw : Nat → Nat → Nat → F192} {eF : Nat → F192} {p : BitVec 64}

omit [Host] in
theorem ExpandJob.In.width [Kraken.Labels] {y : ExpandJob} {e : DataMem} (_ : y.In e) : 0 < y.s.width := by unfold Summand.width; omega

/-- No object is the whole memory: a worker's slot is off all. -/
theorem ex_lt (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) {r : BitVec 64 × Nat} (hr : r ∈ y.objs) : r.2 < 2 ^ 64 := by
  by_contra hn
  refine (hp.slot c.worker V.claim.2.2 (y.slot c.worker) ?_).2.2 ⟨r, hr, ?_⟩
  · show (y.slot c.worker - y.slot c.worker).toNat < 1184
    simp
  · unfold InRange
    have := (y.slot c.worker - r.1).isLt
    omega

theorem ex_obj (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) {a : BitVec 64} {n : Nat} (hr : (a, n) ∈ y.objs) {o l : Nat} (h0 : 0 < l) (hl : o + l ≤ n) : Obj x (off a o) l := by
  have hw : a.toNat + n ≤ 2 ^ 64 := hp.noWrap _ hr
  have h1 : n < 2 ^ 64 := ex_lt V hp hr
  have e1 : (off a o).toNat = a.toNat + o := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨by unfold NoWrap; omega, h0, fun i hi ↦ V.rd _ (.inl ⟨_, hr, inRange_at a (by dsimp only; omega) (by dsimp only; omega)⟩)⟩

theorem ex_obj0 (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) {a : BitVec 64} {n : Nat} (hr : (a, n) ∈ y.objs) (h0 : 0 < n) : Obj x a n := by
  have := ex_obj V hp hr (o := 0) h0 (by omega)
  rwa [off_zero'] at this

/-- A word of an object, as at the dispatch's start. -/
theorem ex_word (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) {a : BitVec 64} {n o : Nat} (hr : (a, n) ∈ y.objs) (ho : o + 8 ≤ n) {v : BitVec 64} (h : WAt e a o v) : WAt x.m0.dmem a o v := by
  have h1 : n < 2 ^ 64 := ex_lt V hp hr
  exact h.of_agree fun t ht ↦ V.mem _ ⟨_, hr, inRange_ofNat (by dsimp only; omega) (by dsimp only; omega)⟩

/-- **A word of the chain.** -/
theorem ex_num (hi : y.In e) (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) {a : BitVec 64} {ws : List Nat} (hk : (a, ws) ∈ y.chain) (i : Nat) {v : Nat} (hv : ws[i]? = some v) :
    WAt x.m0.dmem a (8 * i) (BitVec.ofNat 64 v) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  exact ex_word V hp (ExpandJob.mem_chain hk) (by dsimp only; omega) (wAt_of_wordAt (hi.words _ hk i hlt))

theorem ex_addr (hi : y.In e) (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) {a : BitVec 64} {ws : List Nat} (hk : (a, ws) ∈ y.chain) (i : Nat) {v : BitVec 64} (hv : ws[i]? = some v.toNat) :
    WAt x.m0.dmem a (8 * i) v := by
  have := ex_num hi V hp hk i hv
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- The chain's object `k`. -/
theorem ex_co (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) {a : BitVec 64} {ws : List Nat} (hk : (a, ws) ∈ y.chain) (h0 : 0 < 8 * ws.length) : Obj x a (8 * ws.length) :=
  ex_obj0 V hp (ExpandJob.mem_chain hk) h0

theorem ex_slot (hi : y.In e) (V : y.Sees e tb c x) : WObj x (y.slot c.worker) 1184 ∧ (y.slot c.worker).toNat % 32 = 0 := by
  have hw := V.claim.2.2
  have hs := hi.slotsEnd
  unfold NoWrap at hs
  have h1 : 1280 * c.worker + 1280 ≤ 1280 * y.T := by omega
  have es : (y.slot c.worker).toNat = y.slots.toNat + 1280 * c.worker := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨⟨by unfold NoWrap; omega, by decide, fun i hi ↦ V.own _ (.inl (inRange_ofNat hi (by decide)))⟩, ?_⟩
  have := hi.slotsAlign
  omega

/-- **What the front finds.** -/
theorem ex_fx (hi : y.In e) (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) : FxMem x (y.fx tb c.worker) := by
  have hw := V.claim.2.2
  have hs := hi.slotsEnd
  unfold NoWrap at hs
  have at' : ∀ (k : Nat) {r : BitVec 64 × List Nat}, y.chain[k]? = some r → r ∈ y.chain := fun k _ h ↦ List.mem_of_getElem? h
  have gg : ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → Obj x (gotAddr l) 8 ∧ WAt x.m0.dmem (gotAddr l) 0 (Kraken.label! l).toBitVec := fun l hl hn ↦ by
    obtain ⟨g1, g2⟩ := V.got l hl hn
    refine ⟨⟨g2, by decide, fun i hi ↦ V.rd _ (.inr (.inr ⟨l, hl, hn, inRange_ofNat hi (by decide)⟩))⟩, ?_⟩
    have : WAt x.m0.dmem (gotAddr l) 0 (BitVec.ofNat 64 (Kraken.label! l).toBitVec.toNat) := wAt_of_wordAt (by rw [off_zero']; exact g1)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have g1 := gg "memset" (by simp [runtimeSyms]) (by decide)
  have g2 := gg "posix_memalign" (by simp [runtimeSyms]) (by decide)
  exact
    { oD := ex_co V hp (at' 0 rfl) (by simp)
      oV := ex_co V hp (at' 1 rfl) (by simp)
      oR := ex_co V hp (at' 2 rfl) (by simp)
      oR' := ex_co V hp (at' 3 rfl) (by simp)
      oI := ex_co V hp (at' 4 rfl) (by simp)
      oZ := ex_obj0 V hp (ExpandJob.mem_four List.mem_cons_self) (by decide)
      oN := ex_co V hp (at' 5 rfl) (by simp)
      oW := ⟨V.numWrap, by decide, fun i hi ↦ V.rd _ (.inr (.inl (inRange_ofNat hi (by decide))))⟩
      oG := g1.1
      oP := g2.1
      oS := (ex_slot hi V).1
      d0 := ex_addr hi V hp (at' 0 rfl) 0 rfl
      d8 := ex_addr hi V hp (at' 0 rfl) 1 rfl
      v0 := ex_addr hi V hp (at' 1 rfl) 0 rfl
      v8 := ex_num hi V hp (at' 1 rfl) 1 rfl
      v16 := ex_num hi V hp (at' 1 rfl) 2 rfl
      r0 := ex_addr hi V hp (at' 2 rfl) 0 rfl
      r16 := ex_addr hi V hp (at' 3 rfl) 0 rfl
      i0 := ex_addr hi V hp (at' 4 rfl) 0 rfl
      i8 := ex_addr hi V hp (at' 4 rfl) 1 rfl
      n0 := ex_num hi V hp (at' 5 rfl) 0 rfl
      w0 := wAt_of_wordAt (by rw [off_zero']; exact V.num)
      g0 := g1.2
      p0 := g2.2
      wkLt := hw
      tLt := by show y.T < _; omega
      sl := rfl
      aS := (ex_slot hi V).2
      aZ := hi.zeroAlign
      nPos := hi.colsPos
      nLt := hi.colsFew }

/-- **What the head of a task finds.** -/
theorem ex_xd (hi : y.In e) (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) : XdMem x y.xd := by
  have at' : ∀ (k : Nat) {r : BitVec 64 × List Nat}, y.chain[k]? = some r → r ∈ y.chain := fun k _ h ↦ List.mem_of_getElem? h
  have hv : (y.chunks, [(y.vec (0 * y.side)).toNat, taskBlocks * y.s.width, y.side, (y.vec (1 * y.side)).toNat, taskBlocks * y.s.width, y.side]) ∈ y.chain := at' 7 rfl
  have hF := at' 8 (r := (y.fcl, [y.blocksA.toNat, y.form.toNat, y.nB.toNat, y.colsP.toNat, y.n, y.halfA.toNat, y.widthA.toNat, y.ent.toNat, y.eqrP.toNat, y.eqr.length])) rfl
  have hs := hi.stateEnd
  unfold NoWrap at hs
  have q0 : 0 < y.side := Nat.mul_pos hi.large.1 hi.width
  exact
    { oM := ex_co V hp (at' 6 rfl) (by simp)
      oV := ex_co V hp hv (by simp)
      oF := ex_co V hp hF (by simp)
      oB := ex_co V hp (at' 9 rfl) (by simp)
      oN := ex_co V hp (at' 10 rfl) (by simp)
      oH := ex_co V hp (at' 11 rfl) (by simp)
      oW := ex_co V hp (at' 12 rfl) (by simp)
      oU := ex_co V hp (at' 14 rfl) (by simp)
      m0 := ex_addr hi V hp (at' 6 rfl) 0 rfl
      m8 := ex_addr hi V hp (at' 6 rfl) 1 rfl
      v0 := fun j hj ↦ by
        interval_cases j
        exacts [ex_addr hi V hp hv 0 rfl, ex_addr hi V hp hv 3 rfl]
      v8 := fun j hj ↦ by
        interval_cases j
        exacts [ex_num hi V hp hv 1 rfl, ex_num hi V hp hv 4 rfl]
      v16 := fun j hj ↦ by
        interval_cases j
        exacts [ex_num hi V hp hv 2 rfl, ex_num hi V hp hv 5 rfl]
      f0 := ex_addr hi V hp hF 0 rfl
      f8 := ex_addr hi V hp hF 1 rfl
      f16 := ex_addr hi V hp hF 2 rfl
      f24 := ex_addr hi V hp hF 3 rfl
      f32 := ex_num hi V hp hF 4 rfl
      f40 := ex_addr hi V hp hF 5 rfl
      f48 := ex_addr hi V hp hF 6 rfl
      f56 := ex_addr hi V hp hF 7 rfl
      f64 := ex_addr hi V hp hF 8 rfl
      f72 := ex_num hi V hp hF 9 rfl
      b0 := ex_num hi V hp (at' 9 rfl) 0 rfl
      n0 := ex_num hi V hp (at' 10 rfl) 0 rfl
      h0 := ex_num hi V hp (at' 11 rfl) 0 rfl
      w0 := ex_num hi V hp (at' 12 rfl) 0 rfl
      u0 := ex_addr hi V hp (at' 14 rfl) 0 rfl
      u8 := ex_num hi V hp (at' 14 rfl) 1 rfl
      wPos := hi.width
      nPos := hi.colsPos
      nLt := hi.colsFew
      small := by show 192 * y.side < 2 ^ 64; omega
      usedLt := ex_lt V hp (ExpandJob.mem_chain (at' 18 (r := (y.usedP, y.s.used)) rfl)) }

/-- **The columns.** -/
theorem ex_col (hi : y.In e) (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) : ColMem x y.xd y.colP y.cw := by
  have hC : (y.colsP, (y.cols.zipIdx).flatMap fun c ↦ [(y.colP c.2).toNat, c.1.length]) ∈ y.chain := List.mem_of_getElem? (i := 19) rfl
  have hU : (y.usedP, y.s.used) ∈ y.chain := List.mem_of_getElem? (i := 18) rfl
  have hl := pairs_len (fun c : List K × Nat ↦ (y.colP c.2).toNat) (fun c ↦ c.1.length) y.cols 0
  have hb := hi.large
  have hs := hi.stateEnd
  unfold NoWrap at hs
  have q0 : y.blocks ≤ y.side := Nat.le_mul_of_pos_right _ hi.width
  refine ⟨fun c hc ↦ ?_, fun i hu ↦ ?_, hb.2, by show 16 * y.half + 128 < _; omega⟩
  · have hc : c < y.cols.length := hc
    obtain ⟨w0, w1⟩ := pairs_get (fun c : List K × Nat ↦ (y.colP c.2).toNat) (fun c ↦ c.1.length) y.cols 0 c hc
    dsimp only at w0 w1
    rw [Nat.zero_add] at w0
    have el := hi.colLen _ (List.getElem_mem hc)
    rw [el] at w1
    have h0 := ex_addr hi V hp hC _ w0
    have h1 := ex_num hi V hp hC _ w1
    have hm := ExpandJob.mem_col hc
    rw [el] at hm
    refine ⟨ex_obj V hp (ExpandJob.mem_chain hC) (by decide) (by dsimp only; rw [hl]; omega), WAt.off.2 ?_, WAt.off.2 ?_, ex_obj0 V hp hm (show 0 < 8 * (2 * y.half) by omega), fun r hr ↦ ?_⟩
    · rw [show 16 * c + 0 = 8 * (2 * c) by omega]; exact h0
    · rw [show 16 * c + 8 = 8 * (2 * c + 1) by omega]; exact h1
    · have hr : r < 2 * y.half := hr
      refine ex_word V hp hm (by omega) ?_
      have h2 := wAt_wordBytes ((ProverAsm.Commit.X64.Twiddle.KsAt.word (hi.cols c hc) (i := r) (by rw [el]; exact hr)))
      have h2 := WAt.off.1 (show WAt e (off (y.colP c) (8 * r)) 0 _ from h2)
      unfold ExpandJob.cw
      rw [getD_get _ hc]
      exact h2
  · have hu : i < y.s.used.length := hu
    refine ⟨ex_obj V hp (ExpandJob.mem_chain hU) (by decide) (by dsimp only; omega), WAt.off.2 ?_, ?_⟩
    · rw [Nat.add_zero]
      exact ex_num hi V hp hU i (by show _ = some (y.s.used.getD i 0); rw [getD_get _ hu]; exact List.getElem?_eq_getElem hu)
    · show y.s.used.getD i 0 < _
      rw [getD_get _ hu]
      exact hi.usedLt _ (List.getElem_mem hu)

/-- A term of a linear form. -/
theorem ex_term (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) {q : BitVec 64} {L : Lin} (hr : (q, 256 * L.length) ∈ y.objs) (hq : q.toNat % 32 = 0) (h : SplatsAt e q L) {i : Nat} (hl : i < L.length)
    {w : Nat → F192} (hw : VecW e (off q (256 * i + 64)) w) : TermAt x (off q (256 * i)) (L.getD i default).1 w := by
  have hwr : q.toNat + 256 * L.length ≤ 2 ^ 64 := hp.noWrap _ hr
  have h1 : 256 * L.length < 2 ^ 64 := ex_lt V hp hr
  refine ⟨ex_obj V hp hr (by decide) (by omega), ?_, ?_, ?_⟩
  · have : (off q (256 * i)).toNat = q.toNat + 256 * i := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    omega
  · rw [getD_get _ hl]
    exact WAt.off.2 (ex_word V hp hr (by omega) (WAt.off.1 (wAt_usize (h i hl).1)))
  · rw [off_off']
    exact VecW.of_agree hw fun j hj ↦ V.mem _ ⟨_, hr, inRange_at q (by dsimp only; omega) (by dsimp only; omega)⟩

/-- A table of the reduction. -/
theorem ex_table (hi : y.In e) (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) {l : Label} (ht : (l, reduceNibbles ++ reduceNibbles) ∈ ExpandJob.tables) (ha : tableAlign l = 32) : TblAt l x := by
  have hc := hi.const _ ht
  have hm : ((Kraken.label! l).toBitVec, 32) ∈ y.objs := ExpandJob.mem_table ht
  have h2 := hc.2
  dsimp only at h2
  rw [ha] at h2
  exact ⟨ex_obj0 V hp hm (by decide), h2, bytesAt_agree hc.1 fun i hi' ↦ V.mem _ ⟨_, hm, inRange_ofNat hi' (by dsimp only; decide)⟩⟩

/-- **What `entries` reads.** -/
theorem ex_ent (hi : y.In e) (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) (H : y.Els e lw rw eF) : EntSt x (y.eg lw rw) y.s.used := by
  have at' : ∀ (k : Nat) {r : BitVec 64 × List Nat}, y.chain[k]? = some r → r ∈ y.chain := fun k _ h ↦ List.mem_of_getElem? h
  have hE := at' 15 (r := (off y.ent 8, [y.linV.toNat, y.form.toNat, y.rightsV.toNat])) rfl
  have hL := at' 16 (r := (off y.linV 8, [y.linP.toNat, y.s.lin.length])) rfl
  have hF := at' 13 (r := (off y.form 32, [y.groupsP.toNat, y.s.groups.length])) rfl
  have hR := at' 17 (r := (off y.rightsV 8, [y.rightsP.toNat, y.s.groups.length])) rfl
  have mL : (y.linP, 256 * y.s.lin.length) ∈ y.objs := ExpandJob.mem_four (by simp)
  have cov := hi.covers
  refine ⟨ex_co V hp hE (by simp), ex_co V hp hL (by simp), ex_co V hp hF (by simp), ex_co V hp hR (by simp), ex_addr hi V hp hE 0 rfl, ex_addr hi V hp hE 1 rfl, ex_addr hi V hp hE 2 rfl, ex_addr hi V hp hL 0 rfl, ex_num hi V hp hL 1 rfl,
    ex_addr hi V hp hF 0 rfl, ex_num hi V hp hF 1 rfl, ex_addr hi V hp hR 0 rfl, ex_num hi V hp hR 1 rfl, ?_, fun i hl ↦ ?_, fun g hg ↦ ?_, ?_, hi.colsFew⟩
  · show y.s.lin.length < _
    have : 256 * y.s.lin.length < 2 ^ 64 := ex_lt V hp mL
    omega
  · have hl : i < y.s.lin.length := hl
    have hu : (y.s.lin.getD i default).1 ∈ y.s.used := by rw [getD_get _ hl]; exact cov.1 _ (List.getElem_mem hl)
    exact ⟨ex_term V hp mL hi.linAlign hi.lin hl (H.lin i hl).1, hi.usedLt _ hu, hu⟩
  · have hg : g < y.s.groups.length := hg
    obtain ⟨m1, m2⟩ := ExpandJob.mem_group (y := y) hg
    have mR := ExpandJob.mem_right (y := y) hg
    have hu := cov.2 (y.s.groups.getD g default) (by rw [getD_get _ hg]; exact List.getElem_mem hg)
    have hr := hi.rights g hg
    rw [← getD_get default hg] at hr
    refine ⟨⟨ex_co V hp m1 (by simp), ex_num hi V hp m1 0 rfl⟩, ⟨hi.usedLt _ hu.1, hu.1⟩, ⟨ex_co V hp m2 (by simp), ex_addr hi V hp m2 0 rfl, ex_num hi V hp m2 1 rfl⟩, ?_, fun i hl ↦ ?_⟩
    · show (y.s.groups.getD g default).2.length < _
      have : 256 * (y.s.groups.getD g default).2.length < 2 ^ 64 := ex_lt V hp mR
      omega
    · have hl : i < (y.s.groups.getD g default).2.length := hl
      have hu' : ((y.s.groups.getD g default).2.getD i default).1 ∈ y.s.used := by rw [getD_get _ hl]; exact hu.2 _ (List.getElem_mem hl)
      exact ⟨ex_term V hp mR hr.2 hr.1 hl (H.right g hg i hl).1, hi.usedLt _ hu', hu'⟩
  · exact ex_table hi V hp (List.mem_cons_of_mem _ List.mem_cons_self) rfl

/-! ## A task's bytes -/

omit [Host] in
theorem ExpandJob.vec_add (y : ExpandJob) (a b : Nat) : off (y.vec a) (192 * b) = y.vec (a + b) := by
  rw [ExpandJob.vec, off_off', ← Nat.mul_add]
  rfl

omit [Host] in
/-- Vector `v` of task `t`'s part of the half `j`. -/
theorem ex_vec {t j v : Nat} (hj : j < 2) (hv : v < y.xd.nb t * y.s.width) : j * y.side + 16 * t * y.s.width + v ∈ y.taskVecs t := by
  have hw : 0 < y.s.width := by unfold Summand.width; omega
  have hk : v / y.s.width < min 16 (y.blocks - 16 * t) := (Nat.div_lt_iff_lt_mul hw).2 hv
  have he := Nat.div_add_mod v y.s.width
  have hm := Nat.mod_lt v hw
  generalize v / y.s.width = a at hk he
  generalize v % y.s.width = b at he hm
  simp only [ExpandJob.taskVecs, taskRange, taskBlocks, List.mem_flatMap, List.mem_range'_1, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨16 * t + a, by omega, b, hm, ?_⟩
  have e : (16 * t + a) * y.s.width + b = 16 * t * y.s.width + v := by rw [Nat.add_mul, Nat.mul_comm a]; omega
  interval_cases j
  · left; omega
  · right; rw [Nat.add_mul, show y.side = y.blocks * y.s.width from rfl, Nat.one_mul]; omega

omit [Host] in
/-- Every vector of a task is one of a block `b` of the task, column `d`, in the half `j`. -/
theorem vec_ex {t v : Nat} (hv : v ∈ y.taskVecs t) : ∃ j < 2, ∃ b < y.xd.nb t, ∃ d < y.s.width, v = j * y.side + 16 * t * y.s.width + (b * y.s.width + d) := by
  obtain ⟨j, hj, b, d, h1, h2, hb, hd, rfl⟩ := mem_pairVecs (show v ∈ pairVecs y.s.width y.blocks taskBlocks t from hv)
  have h1 : t * 16 ≤ b := h1
  have h2 : b < (t + 1) * 16 := h2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 16 * t ≤ b by omega)
  refine ⟨j, hj, k, ?_, d, hd, ?_⟩
  · show k < min 16 (y.blocks - 16 * t)
    omega
  · rw [show y.side = y.blocks * y.s.width from rfl, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    omega

/-- A task's part of the half `j`. -/
theorem ex_part (hi : y.In e) {t j : Nat} (ht : 16 * t < y.blocks) (hj : j < 2) : (y.vec (j * y.side + 16 * t * y.s.width)).toNat = y.base.toNat + 192 * (j * y.side + 16 * t * y.s.width) ∧
    NoWrap (y.vec (j * y.side + 16 * t * y.s.width)) (192 * (y.s.width * y.xd.nb t)) ∧ 0 < y.s.width * y.xd.nb t ∧ j * y.side + 16 * t * y.s.width + y.s.width * y.xd.nb t ≤ (j + 1) * y.side := by
  have h1 : 16 * t * y.s.width + y.s.width * y.xd.nb t ≤ y.side := by
    rw [Nat.mul_comm y.s.width, ← Nat.add_mul]
    refine Nat.mul_le_mul_right _ ?_
    show 16 * t + min 16 (y.blocks - 16 * t) ≤ y.blocks
    omega
  have h2 : (j + 1) * y.side ≤ 2 * y.side := Nat.mul_le_mul_right _ hj
  have h3 : 0 < y.s.width * y.xd.nb t := Nat.mul_pos hi.width (show 0 < min 16 (y.blocks - 16 * t) by omega)
  have h4 : j * y.side + 16 * t * y.s.width + y.s.width * y.xd.nb t ≤ (j + 1) * y.side := by rw [Nat.add_mul j, Nat.one_mul]; omega
  have h6 := hi.stateEnd
  unfold NoWrap at h6 ⊢
  have h5 : (y.vec (j * y.side + 16 * t * y.s.width)).toNat = y.base.toNat + 192 * (j * y.side + 16 * t * y.s.width) := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨h5, ?_, h3, h4⟩
  rw [h5]
  omega

omit [Host] in
/-- **A task's own bytes of the half `j`.** -/
theorem ex_own {t j : Nat} (hj : j < 2) (hc : t ∈ tasksOf c) {i : Nat} (hi : i < 192 * (y.s.width * y.xd.nb t)) : y.own c (y.vec (j * y.side + 16 * t * y.s.width) + BitVec.ofNat 64 i) := by
  refine ⟨t, hc, _, ex_vec hj (v := i / 192) (by rw [Nat.mul_comm]; omega), ?_⟩
  rw [← y.vec_add, show y.vec (j * y.side + 16 * t * y.s.width) + BitVec.ofNat 64 i = off (y.vec (j * y.side + 16 * t * y.s.width)) (192 * (i / 192)) + BitVec.ofNat 64 (i % 192) by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]]
  exact inRange_ofNat (Nat.mod_lt _ (by decide)) (by decide)

omit [Host] in
theorem ex_own_in {t j : Nat} (hj : j < 2) (hc : t ∈ tasksOf c) {q : BitVec 64} (hq : InRange (y.vec (j * y.side + 16 * t * y.s.width)) (192 * (y.s.width * y.xd.nb t)) q) : y.own c q := by
  have := ex_own (y := y) hj hc hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [Host] in
theorem ex_at (t j : Nat) : off (y.xd.b j) (192 * (16 * t * y.s.width)) = y.vec (j * y.side + 16 * t * y.s.width) := y.vec_add _ _

/-- **What the blocks of task `t` find**, the scratch at `p` off the claim's other bytes. -/
theorem ex_bc (hi : y.In e) (V : y.Sees e tb c x) (hp : Places y.T (taskCount y.blocks taskBlocks) J y.objs y.slotV y.own) (H : y.Els e lw rw eF) (oP : WObj x p (2048 * y.n)) (aP : p.toNat % 32 = 0) (dP : ∀ q, InRange p (2048 * y.n) q → ¬ y.W c q)
    {t : Nat} (hc : t ∈ tasksOf c) (ht : 16 * t < y.blocks) : BcMem x ((y.tx lw rw eF p c.worker).q t) := by
  obtain ⟨oS, aS⟩ := ex_slot hi V
  have P := fun j (hj : j < 2) ↦ ex_part hi ht hj
  have X := ex_xd hi V hp
  have w01 : ∀ j < 2, WObj x (y.vec (j * y.side + 16 * t * y.s.width)) (192 * (y.s.width * y.xd.nb t)) := fun j hj ↦ ⟨(P j hj).2.1, by have := (P j hj).2.2.1; omega, fun i hi ↦ V.own _ (.inr (ex_own hj hc hi))⟩
  have al : ∀ j < 2, (y.vec (j * y.side + 16 * t * y.s.width)).toNat % 32 = 0 := fun j hj ↦ by
    rw [(P j hj).1]
    have := hi.stateAlign
    omega
  have sS : ∀ j < 2, Apart (y.vec (j * y.side + 16 * t * y.s.width)) (192 * (y.s.width * y.xd.nb t)) (y.slot c.worker) 1184 := fun j hj ↦
    apart_of_disj (P j hj).2.1 oS.1 (by have := (P j hj).2.2.1; omega) (by decide) fun q hq ↦ (hp.own c V.claim q (ex_own_in hj hc hq)).2.2.2 _ V.claim.2.2
  have sP : ∀ j < 2, Apart (y.vec (j * y.side + 16 * t * y.s.width)) (192 * (y.s.width * y.xd.nb t)) p (2048 * y.n) := fun j hj ↦
    apart_of_disj (P j hj).2.1 oP.1 (by have := (P j hj).2.2.1; omega) oP.2.1 fun q hq hq' ↦ dP q hq' (.inr (ex_own_in hj hc hq))
  have hlen := hi.eqrLen
  have hb := hi.large
  have nbl : 16 * t + y.xd.nb t ≤ y.blocks := by show 16 * t + min 16 (y.blocks - 16 * t) ≤ _; omega
  have mE : (y.eqrP, 24 * y.eqr.length) ∈ y.objs := ExpandJob.mem_four (by simp)
  have elt : 24 * y.eqr.length < 2 ^ 64 := ex_lt V hp mE
  exact
    { E := ex_ent hi V hp H
      oN := X.oN
      n0 := X.n0
      oP := oP
      aP := aP
      oL := by have := w01 0 (by decide); rwa [← ex_at] at this
      oH := by have := w01 1 (by decide); rwa [← ex_at] at this
      aL := by have := al 0 (by decide); rwa [← ex_at] at this
      aH := by have := al 1 (by decide); rwa [← ex_at] at this
      oS := oS
      aS := aS
      lh := by
        show Apart (off (y.xd.b 0) (192 * (16 * t * y.s.width))) (192 * (y.s.width * y.xd.nb t)) (off (y.xd.b 1) (192 * (16 * t * y.s.width))) (192 * (y.s.width * y.xd.nb t))
        rw [ex_at, ex_at]
        left
        rw [(P 0 (by decide)).1, (P 1 (by decide)).1]
        have := (P 0 (by decide)).2.2.2
        omega
      lp := by have := sP 0 (by decide); rwa [← ex_at] at this
      hp := by have := sP 1 (by decide); rwa [← ex_at] at this
      ls := by have := sS 0 (by decide); rwa [← ex_at] at this
      hs := by have := sS 1 (by decide); rwa [← ex_at] at this
      ps := apart_of_disj oP.1 oS.1 oP.2.1 (by decide) fun q hq hq' ↦ dP q hq (.inl hq')
      nb16 := Nat.min_le_left _ _
      eqO := fun b hb ↦ ex_obj V hp mE (by decide) (by
        have hb : b < y.xd.nb t := hb
        show 192 * (16 * t + b) + 192 ≤ _
        omega)
      eqW := fun b hb i hi' ↦ by
        have hb : b < y.xd.nb t := hb
        have h1 := (H.e (8 * (16 * t + b) + i / 3) (by omega)).1 (i % 3) (Nat.mod_lt _ (by decide))
        refine WAt.off.2 ?_
        show WAt x.m0.dmem y.eqrP (192 * (16 * t + b) + 8 * i) _
        rw [show 192 * (16 * t + b) + 8 * i = 24 * (8 * (16 * t + b) + i / 3) + 8 * (i % 3) by omega]
        exact ex_word V hp mE (by omega) h1
      elB := by show 8 * (16 * t + y.xd.nb t) ≤ y.eqr.length; omega
      elLt := by show y.eqr.length < 2 ^ 64; omega
      tb := ex_table hi V hp List.mem_cons_self rfl
      grpU := fun g hg ↦ by
        have hg : g < y.s.groups.length := hg
        show (y.s.groups.getD g default).1 ∈ y.s.used
        exact (hi.covers.2 _ (by rw [getD_get _ hg]; exact List.getElem_mem hg)).1
      stk := V.stk }

end

end

end ProverAsm.Bus.X64.Table
