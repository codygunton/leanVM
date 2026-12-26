module

public import ProverAsm.Commit.X64.CommitBounds
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Witness.EntrySource

/-!
# `commit_keeping`'s entry is satisfiable at its real stack

`keep_spec_at` proves `commit_keeping`'s contract at the starts that meet `CommitPre` and `CommitEntry`, with
`commitStack S0` bytes of stack. Here one state of `cpu::prove_execution` at directive `3267` meets all of it at once:

- `commitStack 4832 = 42168` bytes of stack below the `2888`-byte frame (`S0 = 4832`, the bytes that `POOL`'s setup
  takes of the runtime's budget);
- the message, one lane of two words, in a live heap block (`CommitEntry` from `commitEntry_of_sources`);
- the gathered passes' own jump table (`gatheredJt`), as its caller has it (`TableSource`).

`commit_sat_one` has one thread. `commit_sat_two` has two: worker `1` started, its thread's parker word `0` and its
scratch empty. That pool is a stated state: no run of the pool's setup is shown to reach it.

The memory is `Witness/Commit.lean`'s (`dm`) with regions written over it (`Grown`): the stack, and for two threads the
pool. `commitPre_grown` carries `commit_pre_prove`'s clauses to it.
-/

@[expose] public section

namespace ProverAsm.Witness.Commit

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.KeccakHash XmssAsm.Witness
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs ProverAsm.Commit.X64 ProverAsm.Commit.X64.Keep

/-! ## Regions by number -/

/-- The regions `rs` and `rs'` do not wrap around and are apart, by number. -/
abbrev Num (rs rs' : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ rs, ∀ r' ∈ rs', r.1.toNat + r.2 ≤ 2 ^ 64 ∧ r'.1.toNat + r'.2 ≤ 2 ^ 64 ∧
    (r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat)

theorem Num.sub {A B A' B' : List (BitVec 64 × Nat)} (h : Num A B) (ha : ∀ r ∈ A', r ∈ A) (hb : ∀ r ∈ B', r ∈ B) :
    RegionsApart A' B' :=
  regionsApart_of _ _ fun r hr r' hr' ↦ h r (ha r hr) r' (hb r' hr')

theorem mem_with {α : Type} {r x : α} {A B C D E F : List α} (h : r ∈ x :: A ++ E) :
    r ∈ x :: A ++ B ++ C ++ D ++ E ++ F := by
  simp only [List.mem_append, List.mem_cons] at h ⊢
  tauto

theorem mem_tables {α : Type} {r x : α} {A B C D E F : List α} (h : r ∈ B ++ C ++ D ++ F) :
    r ∈ x :: A ++ B ++ C ++ D ++ E ++ F := by
  simp only [List.mem_append, List.mem_cons] at h ⊢
  tauto

theorem mem_ro {α : Type} {r x p a b i t : α} {A B C E : List α} (h : r ∈ B ++ C ++ [p, a, b] ++ [t]) :
    r = p ∨ r ∈ x :: A ++ B ++ C ++ [a, b] ++ E ++ [i, t] := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

theorem inRange_off {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-! ## Memory written over `dm` -/

/-- The bytes of stack below the frame: `commitStack` of a runtime budget of `4832` bytes. -/
abbrev SJ : Nat := 42168

theorem commitStack_SJ : commitStack 4832 = SJ := by rw [commitStack_eq]; decide +kernel

/-- **`d` is `dm` with the regions `ov` written**: `dm`'s bytes stay mapped and hold their values off `ov`, the stack
below the frame is mapped, and the hole is not. -/
structure Grown (ov : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  kept : Kept dm d
  same : ∀ p, ¬ InRegions ov p → d.get? p = dm.get? p
  stk : Mapped d (rspO - BitVec.ofNat 64 SJ) SJ
  hole : HoleUnmapped d

theorem kept_storeBytes (d : DataMem) (a : BitVec 64) (bs : List UInt8) : Kept d (storeBytes d a bs) := by
  have key : ∀ (l : List (UInt8 × Nat)) (m : DataMem) (p : BitVec 64), (m.get? p).isSome →
      ((l.foldl (fun m (b, i) => m.insert (a + BitVec.ofNat 64 i) b) m).get? p).isSome := by
    intro l
    induction l with
    | nil => intro _ _ h; exact h
    | cons y ys ih =>
      intro m p h
      simp only [List.foldl_cons]
      refine ih _ p ?_
      simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] at h ⊢
      split
      · rfl
      · exact h
  exact fun p h ↦ key _ d p h

theorem kept_storeAll : ∀ (l : List Ent) (d : DataMem), Kept d (storeAll d l)
  | [], _ => fun _ h ↦ h
  | e :: l, d => fun p h ↦ kept_storeAll l _ p (kept_storeBytes d e.1 e.2.2 p h)

/-- The regions `ov`, the stack first, written over `dm`. -/
theorem grown_storeAll {ov : List Ent} (hl : ∀ e ∈ ov, e.2.2.length = e.2.1)
    (hlay : LayOk (ov.map fun e ↦ (e.1, e.2.1))) (hb : ∀ r ∈ ov.map fun e ↦ (e.1, e.2.1), r.1.toNat + r.2 ≤ 2 ^ 62)
    (hs : (rspO - BitVec.ofNat 64 SJ, SJ, z SJ) ∈ ov) :
    Grown (ov.map fun e ↦ (e.1, e.2.1)) (storeAll dm ov) := by
  have same : ∀ p, ¬ InRegions (ov.map fun e ↦ (e.1, e.2.1)) p → (storeAll dm ov).get? p = dm.get? p := fun p hp ↦
    get?_storeAll_out p ov dm fun e he i hi hep ↦ hp ⟨_, List.mem_map_of_mem he, by
      rw [← hep]
      exact inRange_off (hl e he ▸ hi)⟩
  refine ⟨kept_storeAll ov dm, same, mapped_of (holdsAt_storeAll ov dm hl hlay _ hs) SJ
    (Nat.le_of_eq List.length_replicate.symm), fun q hq ↦ ?_⟩
  rw [same q ?_]
  · exact holeUnmapped_dm q hq
  · rintro ⟨r, hr, hin⟩
    have h1 := hb r hr
    have h2 := hq.1
    simp only [InRange, BitVec.toNat_sub] at hin
    have := r.1.isLt
    have := q.isLt
    omega

section
variable {ov : List (BitVec 64 × Nat)} {d : DataMem}

/-- A region off `ov` keeps its bytes. -/
theorem Grown.ag (h : Grown ov d) {K : List (BitVec 64 × Nat)} (hK : Num K ov) {a : BitVec 64} {n : Nat}
    (hm : (a, n) ∈ K) : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = dm.get? (a + BitVec.ofNat 64 i) := fun _ hi ↦
  h.same _ (hK.sub (fun _ hr ↦ hr) (fun _ hr ↦ hr) _ ⟨_, hm, inRange_off hi⟩)

theorem ag_sub {d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = dm.get? (a + BitVec.ofNat 64 i)) {o k : Nat} (hk : o + k ≤ n) :
    ∀ i < k, d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      dm.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
  rw [add_ofNat_add]
  exact h _ (by omega)

theorem Grown.map (h : Grown ov d) {a : BitVec 64} {n : Nat} (hm : Mapped dm a n) : Mapped d a n :=
  fun i hi ↦ h.kept _ (hm i hi)

theorem bytes_ag {a : BitVec 64} {bs : List UInt8} (hb : BytesAt dm a bs)
    (h : ∀ i < bs.length, d.get? (a + BitVec.ofNat 64 i) = dm.get? (a + BitVec.ofNat 64 i)) : BytesAt d a bs :=
  fun i hi ↦ (h i hi).trans (hb i hi)

/-! ## The regions of `commit_keeping`'s start -/

/-- The stack with the return address. -/
abbrev stkR : BitVec 64 × Nat := (rspO - BitVec.ofNat 64 SJ, SJ + 8)

/-- Every region of `CommitPre` and of the jump table at `sP` but the pool, the statics and the scratches. -/
def allR : List (BitVec 64 × Nat) :=
  rsP ++ proveCommitLoc.frame sP ++ [stkR, (rspO - BitVec.ofNat 64 8, 2888 + 8), (0x80600, 16)] ++
    (vtableRegions (dispatchVtables transformVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel])

/-- The regions of `dm` that the clauses read. -/
def readR : List (BitVec 64 × Nat) :=
  rsP ++ [(rspO, 2888), (0, 104), (0x80600, 16)] ++ vtableRegions (dispatchVtables transformVtables)

theorem allR_stk : Num (rsP ++ [(0x80600, 16), (0x6008, 8)]) [stkR] := by decide +kernel

theorem allR_static : Num staticLay allR := by decide +kernel

/-- The state at `prove_execution`'s site over the memory `d`. -/
abbrev sJ (d : DataMem) : MachineData := { sP with dmem := d }

theorem offStack_rsP {r : BitVec 64 × Nat} (hr : r ∈ rsP ++ [(0x80600, 16), (0x6008, 8)]) :
    OffStack (sJ d) SJ r.1 r.2 :=
  ⟨(allR_stk r hr _ (List.mem_singleton_self _)).1, (allR_stk r hr _ (List.mem_singleton_self _)).2.2⟩

theorem frameWord_J (h : Grown ov d) (hK : Num readR ov) {o : Nat} (ho : o + 8 ≤ 2888) :
    frameWord (sJ d) o = frameWord sP o :=
  wordOf_congr (ag_sub (h.ag hK (a := rspO) (n := 2888) (by unfold readR; simp)) ho)

/-! ## The clauses at a grown memory -/

variable {σ' : RtState} {T : Nat} {pool wp : BitVec 64} {sc' : Scratches} {pl : List (BitVec 64 × Nat)}

/-- What a pool and a heap need for `commit_keeping`'s start over `d`, by number: the runtime owns nothing, its live
blocks are mapped, apart, above the GOT slots, off the stack, the frame and the jump table; the pool is ready, its
memory in the regions `pl`; and `pl` and the scratches are off everything else. -/
structure Env (d : DataMem) (σ' : RtState) (T : Nat) (pool wp : BitVec 64) (sc' : Scratches)
    (pl : List (BitVec 64 × Nat)) : Prop where
  own : ∀ p, ¬ σ'.own p
  mapped : ∀ b ∈ σ'.live, Mapped d b.1 b.2
  size : ∀ b ∈ σ'.live, 104 ≤ b.1.toNat ∧ b.1.toNat + b.2 < 2 ^ 64 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2
  disj : σ'.live.Pairwise fun b b' ↦ b.1.toNat + b.2 ≤ b'.1.toNat ∨ b'.1.toNat + b'.2 ≤ b.1.toNat
  off : Num σ'.live [stkR, (rspO - BitVec.ofNat 64 8, 2888 + 8), (0x80600, 16)]
  ready : PoolReady σ' T pool wp 0x6000 sc' d
  tb : sc'.tbs 0 = sc
  scOff : sc'.off = 0
  mem : ∀ q, PoolMem pool wp T d q → InRegions pl q
  plGot : ∀ r ∈ pl, 0 + 104 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64
  plStatic : Num pl staticLay
  plAll : Num pl (sc'.regions T ++ (0x6008, 8) :: allR)
  scAll : Num (sc'.regions T) (staticLay ++ allR)

theorem Env.rodata (e : Env d σ' T pool wp sc' pl) {rs : List (BitVec 64 × Nat)} (hm : ∀ r ∈ rs, Mapped d r.1 r.2)
    (hs : ∀ r ∈ rs, r ∈ (0x6008, 8) :: allR) : RodataSafe σ' pool wp T d rs := fun r hr ↦
  ⟨hm r hr, fun _ hi ↦ ⟨e.own _, fun hp ↦ e.plAll.sub (fun _ h ↦ h) (fun r hr ↦ List.mem_append_right _ (hs r hr)) _
    (e.mem _ hp) ⟨r, hr, inRange_off hi⟩⟩⟩

theorem mem_all_rs {r : BitVec 64 × Nat} (h : r ∈ rsP) : r ∈ allR :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem mem_all_frame {r : BitVec 64 × Nat} (h : r ∈ proveCommitLoc.frame sP) : r ∈ allR :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem mem_all_mid {r : BitVec 64 × Nat} (h : r ∈ [stkR, (rspO - BitVec.ofNat 64 8, 2888 + 8), (0x80600, 16)]) :
    r ∈ allR :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem mem_all_inline {r : BitVec 64 × Nat}
    (h : r ∈ vtableRegions (dispatchVtables transformVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) :
    r ∈ allR :=
  List.mem_append_right _ h

/-- `PoolReady`'s bytes and the statics are off the stack, the frame, the scratches and the regions. -/
theorem Env.shared (e : Env d σ' T pool wp sc' pl) :
    SharedApart σ' SJ pool wp T 0x6000 sc'
      ((rspO - BitVec.ofNat 64 8, 2888 + 8) :: (rsP ++ proveCommitLoc.frame sP)) (sJ d) := by
  have hall : ∀ r ∈ (rspO - BitVec.ofNat 64 8, 2888 + 8) :: (rsP ++ proveCommitLoc.frame sP), r ∈ allR := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact mem_all_mid (by simp)
    · exact (List.mem_append.mp hr).elim mem_all_rs mem_all_frame
  refine sharedApart_regions pl staticLay e.mem (fun _ ↦ statics_in addr_topology addr_pool addr_panic)
    (by rw [addr_topology]; exact noWrap_of (by decide +kernel))
    (by rw [addr_pool]; exact noWrap_of (by decide +kernel))
    (e.plStatic.sub (fun _ h ↦ h) fun _ h ↦ h) (regionsApart_of _ _ fun r hr r' hr' ↦ ?_)
    (regionsApart_of _ _ fun r hr r' hr' ↦ ?_) (fun q _ ↦ e.own q) gotAddr_dm (by decide +kernel) fun r hr ↦ ?_
  · obtain rfl := List.mem_singleton.mp hr'
    have hs : stkR ∈ allR := mem_all_mid (by simp)
    rcases List.mem_append.mp hr with hr | hr
    · exact e.plAll r hr stkR (List.mem_append_right _ (List.mem_cons_of_mem _ hs))
    · exact allR_static r hr stkR hs
  · rcases List.mem_append.mp hr with hr | hr
    · refine e.plAll r hr r' ?_
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact List.mem_append_left _ hr'
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (hall r' hr'))
    · rcases List.mem_append.mp hr' with hr' | hr'
      · obtain ⟨h1, h2, h3⟩ := e.scAll r' hr' r (List.mem_append_left _ hr)
        exact ⟨h2, h1, h3.symm⟩
      · exact allR_static r hr r' (hall r' hr')
  · rcases List.mem_append.mp hr with hr | hr
    · exact e.plGot r hr
    · exact (show ∀ r ∈ staticLay, 0 + 104 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64 by decide +kernel) r hr

theorem Env.scStack (e : Env d σ' T pool wp sc' pl) {p : BitVec 64} (hp : InRegions (sc'.regions T) p) :
    ¬ scratchRet (sJ d) SJ p := fun hs ↦
  e.scAll.sub (fun _ h ↦ h) (B' := [stkR]) (fun r hr ↦ List.mem_append_right _
    (mem_all_mid (by rw [List.mem_singleton.mp hr]; simp))) p hp ⟨_, List.mem_singleton_self _, hs⟩

theorem Env.offLive (e : Env d σ' T pool wp sc' pl) {r : BitVec 64 × Nat}
    (hr : r ∈ [stkR, (rspO - BitVec.ofNat 64 8, 2888 + 8), (0x80600, 16)]) : StackOffLive σ' r.1 r.2 := fun b hb ↦
  (e.off b hb r hr).2.2

theorem stackOk_J (h : Grown ov d) : StackOk (sJ d) SJ := by
  refine ⟨show SJ ≤ rspO.toNat by decide +kernel, show rspO.toNat + 8 ≤ 2 ^ 64 by decide +kernel, fun i hi ↦ ?_⟩
  by_cases hs : i < SJ
  · exact h.stk i hs
  · have := h.map stackOkP.2.2 (i - SJ) (by omega)
    rw [show (rspOf (sJ d) - BitVec.ofNat 64 SJ + BitVec.ofNat 64 i : BitVec 64) =
      rspOf sP - BitVec.ofNat 64 0 + BitVec.ofNat 64 (i - SJ) by
        show rspO - _ + _ = rspO - _ + _
        bv_omega]
    exact this

theorem gotSlots_J (h : Grown ov d) (hK : Num readR ov) (e : Env d σ' T pool wp sc' pl) : GotSlots σ' d := by
  have hg : HoldsAt dm (BitVec.ofNat 64 0) (List.replicate 13 (w 0x401000)).flatten := hold 64 (by decide +kernel)
  exact gotSlots_at (g := 0) (v := 0x401000) gotAddr_dm (by decide +kernel)
    (gotWords_of (bytes_ag hg (by
      rw [length_gotW]
      exact h.ag hK (a := 0) (n := 104) (by unfold readR; simp))) (by decide +kernel) (by decide +kernel))
        (by decide +kernel) e.own
    fun b hb ↦ ⟨(e.size b hb).2.1.le, .inl (e.size b hb).1⟩

/-- **`CommitPre` at a grown memory**, at `prove_execution`'s site with `SJ` bytes of stack: every clause on the memory
is `commit_pre_prove`'s, kept off the written regions; the pool's, the heap's and the stack's are `Env`'s. -/
theorem commitPre_grown (h : Grown ov d) (hK : Num readR ov) (e : Env d σ' T pool wp sc' pl) :
    CommitPre rt SJ σ' T pool wp 0x6000 sc' proveCommitLoc (zs 2) (sJ d) := by
  have hP := commit_pre_prove
  have hmsg : proveCommitLoc.msg (sJ d) = 0x50000 :=
    (congrArg (BitVec.ofNat 64) (frameWord_J h hK (o := 1832) (by decide +kernel))).trans msgP
  have hlen : proveCommitLoc.msgLen (sJ d) = 2 := (frameWord_J h hK (o := 1840) (by decide +kernel)).trans lenP
  have hlog : proveCommitLoc.logN (sJ d) = 7 := (frameWord_J h hK (o := 1992) (by decide +kernel)).trans logNP
  have hrate : proveCommitLoc.rate (sJ d) = 1 := (frameWord_J h hK (o := 136) (by decide +kernel)).trans rateP
  have hlive : proveCommitLoc.liveIn (sJ d) := by
    refine ⟨liveInP.1, (frameWord_J h hK (by decide +kernel)).trans liveInP.2.1, ?_⟩
    rw [frameWord_J h hK (o := 1840) (by decide +kernel), frameWord_J h hK (o := 2000) (by decide +kernel),
      frameWord_J h hK (o := 1992) (by decide +kernel)]
    exact liveInP.2.2
  have hrs : ∀ {r}, r ∈ rsP → r ∈ readR := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have hst := stackOk_J h
  have hrsI : ∀ {l : Label}, l ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel] → (addrOf l, 16) ∈ rsP := fun hl ↦ by
    unfold rsP
    refine List.mem_append_right _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [tlsIndexRegions]
  unfold CommitPre at hP ⊢
  dsimp only at hP ⊢
  rw [msgP, lenP, logNP, rateP] at hP
  rw [hmsg, hlen, hlog, hrate, e.tb, e.scOff]
  obtain ⟨h1, h2, hF, -, -, -, hT, hV, hC, hRc, hKs, h12, h13, h14, h15, h16, hrw, hres, hfr, hap, -, -, hro, hin,
    htl, hdt, hcx, -, -⟩ := hP
  refine ⟨h1, h2, ⟨hF.1, hF.2.1, h.map hF.2.2.1, fun i hi ↦ ⟨e.own _, fun hs ↦ ?_⟩, e.shared, hF.2.2.2.2.2.1,
      fun p hs hp ↦ e.scStack hp hs,
      e.offLive (r := (rspO - BitVec.ofNat 64 8, 2888 + 8)) (by simp)⟩,
    ⟨hst, trivial, ⟨fun _ _ _ _ ↦ e.own _, e.disj, fun b hb ↦ ?_⟩, fun p _ ↦ e.own p, gotSlots_J h hK e, ?_⟩,
    e.ready, hlive, fun t ht ↦ ?_, fun v hv ↦ ?_, ?_, ?_, ⟨hKs.1, ?_⟩, h12, h13, h14, h15, h16, ?_,
    fun r hr ↦ h.map (hres r hr), fun r hr ↦ h.map (hfr r hr), hap, ?_, ?_, ?_, ?_, ?_, hdt, hcx,
    e.offLive (r := stkR) (by simp), h.hole⟩
  · -- the frame off the scratches
    exact e.scAll.sub (fun _ hr ↦ hr) (B' := [(rspO - BitVec.ofNat 64 8, 2888 + 8)]) (fun r hr ↦
      List.mem_append_right _ (mem_all_mid (by rw [List.mem_singleton.mp hr]; simp))) _ hs
      ⟨_, List.mem_singleton_self _, inRange_off hi⟩
  · -- the live blocks
    obtain ⟨s1, s2, s3, s4⟩ := e.size b hb
    exact ⟨e.mapped b hb, noWrap_of s2.le, fun h0 ↦ by rw [h0] at s1; exact absurd s1 (by decide +kernel), s3, s4, s2⟩
  · -- the GOT slots off the stack
    exact fun l hl i hi hs ↦ gotApart_at gotAddr_dm (a := rspO - BitVec.ofNat 64 SJ) (n := SJ + 8) (by decide +kernel)
      (by decide +kernel) (.inl (by decide +kernel)) l hl i hi hs
  · -- the tables
    have hm : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ rsP := by
      unfold rsP
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦
          ((Kraken.label! t.1).toBitVec, t.2.length)) ht)))))
    obtain ⟨⟨hb, hal⟩, hmp, -⟩ := hT t ht
    have ho := offStack_rsP (d := d) (List.mem_append_left _ hm)
    exact ⟨⟨bytes_ag hb (h.ag hK (hrs hm)), hal⟩, h.map hmp, ho.1, ho.2⟩
  · -- the vtables
    have hm : (addrOf v.1, vtableCall + 8) ∈ rsP := by
      unfold rsP
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2))
          (List.mem_map_of_mem (f := fun v : Label × Label ↦ (v.1, vtableCall + 8)) hv)))))
    exact ⟨(hV v hv).1.of_agree (ag_sub (h.ag hK (hrs hm)) (le_refl _)), (hV v hv).2⟩
  · have hm : claimOnceSlot ∈ rsP := by unfold rsP; simp
    exact ⟨hC.1.of_agree (h.ag hK (hrs hm)), hC.2⟩
  · have hm : (TranscriptTier.rcAddr, TranscriptTier.rcSize) ∈ rsP := by unfold rsP; simp
    exact bytes_ag hRc fun i hi ↦ h.ag hK (hrs hm) i (Nat.lt_of_lt_of_le hi (by decide +kernel))
  · have hm : (0x50000, 8 * (zs 2).length) ∈ rsP := by unfold rsP; simp
    exact bytes_ag hKs.2 fun i hi ↦ h.ag hK (hrs hm) i (Nat.lt_of_lt_of_le hi (by decide +kernel))
  · -- the regions
    refine ⟨⟨fun r hr ↦ ⟨?_, fun _ _ ↦ e.own _, (hrw.1.1 r hr).2.2⟩, hrw.1.2⟩, fun t ht ↦ ⟨?_, fun _ _ ↦ e.own _,
      (hrw.2.1 t ht).2.2⟩, hrw.2.2⟩
    · exact offStack_rsP (List.mem_append_left _ (mem_with hr))
    · exact offStack_rsP (List.mem_append_left _ (mem_tables ht))
  · exact e.scAll.sub (fun _ hr ↦ hr) fun r hr ↦ List.mem_append_right _
      ((List.mem_append.mp hr).elim mem_all_rs mem_all_frame)
  · -- the panic count
    have hp : TranscriptTier.panicCountAddr = (0x6008 : BitVec 64) := by decide +kernel
    unfold PanicFree
    rw [hp]
    refine ⟨offStack_rsP (r := (0x6008, 8)) (by simp), regionsApart_of _ _ fun r hr r' hr' ↦ ?_⟩
    obtain rfl := List.mem_singleton.mp hr
    have hs : ((0x6008, 8) : BitVec 64 × Nat) ∈ staticLay := by simp [staticLay, staticsLay]
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact allR_static _ hs r' ((List.mem_append.mp hr').elim mem_all_rs mem_all_frame)
    · obtain ⟨k1, k2, k3⟩ := e.scAll r' hr' _ (List.mem_append_left _ hs)
      exact ⟨k2, k1, k3.symm⟩
  · -- the read-only data
    refine e.rodata (fun r hr ↦ h.map (hro r hr).1) fun r hr ↦ ?_
    have hp : TranscriptTier.panicCountAddr = (0x6008 : BitVec 64) := by decide +kernel
    rw [hp] at hr
    have : r = (0x6008, 8) ∨ r ∈ rsP := mem_ro hr
    exact this.elim (fun h ↦ h ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (mem_all_rs h)
  · -- the inlined dispatches
    have hm := h.ag hK (hrs (hrsI (l := inTaskTlsIndexLabel) (by simp)))
    have hmI : (sc + addrOf inTaskDtpoffLabel, 1) ∈ rsP := by unfold rsP; simp
    refine ⟨e.rodata (fun r hr ↦ h.map (hin.1 r hr).1) fun r hr ↦ List.mem_cons_of_mem _ (mem_all_inline hr),
      fun p hp ↦ e.scStack hp, h.map hin.2.2.1, hin.2.2.2.1.of_agree (ag_sub hm (o := 8) (by decide +kernel)), ?_⟩
    rw [e.tb]
    exact hin.2.2.2.2.of_agree (h.ag hK (hrs hmI))
  · have hm := h.ag hK (hrs (hrsI (l := scratchTlsIndexLabel) (by simp)))
    exact ⟨h.map htl.1, htl.2.1, htl.2.2.of_agree (ag_sub hm (o := 8) (by decide +kernel))⟩

/-- **What the caller has of the jump table**, at a grown memory. -/
theorem tableSource_grown (h : Grown ov d) (hK : Num readR ov) (e : Env d σ' T pool wp sc' pl) :
    TableSource jtT 0x6000 SJ σ' T pool wp sc' (sJ d) := by
  have hj := tableSource_prove
  have ha : (Kraken.label! jtT.1).toBitVec = 0x80600 := by decide +kernel
  have hl : jtT.2.length = 16 := by decide +kernel
  have hr : tableRegions [jtT] = [(0x80600, 16)] := by
    show [((Kraken.label! jtT.1).toBitVec, jtT.2.length)] = _
    rw [ha, hl]
  have hmid : ((0x80600, 16) : BitVec 64 × Nat) ∈ allR := mem_all_mid (by simp)
  have hag := h.ag hK (a := 0x80600) (n := 16) (by unfold readR; simp)
  have hma := hj.rodata
  rw [hr] at hma
  refine ⟨⟨bytes_ag hj.data.1 (by rw [ha, hl]; exact hag), hj.data.2⟩, hj.noWrap, fun b hb i hi hin ↦ ?_, hj.got, ?_,
    ?_, ?_, hj.statics, ?_⟩
  · rw [ha, hl] at *
    exact (Num.sub e.off (fun _ hr ↦ hr) (B' := [(0x80600, 16)]) (fun r hr ↦ by
      rw [List.mem_singleton.mp hr]; simp)) _ ⟨b, hb, hin⟩ ⟨_, List.mem_singleton_self _, inRange_off hi⟩
  · show Apart _ _ (rspO - BitVec.ofNat 64 SJ) (SJ + 2888)
    unfold Apart
    decide +kernel
  · rw [hr]
    exact e.rodata (fun r hr ↦ h.map (hma r hr).1) fun r hr ↦ List.mem_cons_of_mem _
      (by rw [List.mem_singleton.mp hr]; exact hmid)
  · rw [hr]
    exact e.scAll.sub (fun _ hr ↦ hr) fun r hr ↦
      List.mem_append_right _ (by rw [List.mem_singleton.mp hr]; exact hmid)
  · have : imageRw sc' = imageRw scr := by unfold imageRw; rw [e.tb]
    rw [this]
    exact hj.image

/-- The pinned jump table is the witness's: every arm's label is at address `0`. -/
theorem gatheredJt_eq : gatheredJt = jtT := by decide +kernel

/-- **`commit_keeping`'s start is satisfiable**, on a pool and heap `Env` with the message's block live: `CommitPre`,
`CommitEntry` with the gathered passes' jump table, both sources of `CommitEntry`, and the stacks of `keep_spec_at`. -/
theorem commitSat_grown (h : Grown ov d) (hK : Num readR ov) (e : Env d σ' T pool wp sc' pl)
    (hb : (0x50000, 16) ∈ σ'.live) :
    CommitPre rt (commitStack 4832) σ' T pool wp 0x6000 sc' proveCommitLoc (zs 2) (sJ d) ∧
      (proveCommitLoc.msg (sJ d), 8 * (zs 2).length) ∈ σ'.live ∧
      TableSource gatheredJt 0x6000 (commitStack 4832) σ' T pool wp sc' (sJ d) ∧
      CommitEntry proveCommitLoc gatheredJt 0x6000 (commitStack 4832) σ' T pool wp sc' (zs 2) (sJ d) ∧
      TransformFits (transformStack 4832) (absorbStack 4832) ∧ transformStack 4832 + 8 ≤ commitStack 4832 ∧
      commitStack 4832 < 46824 := by
  have hC := commitPre_grown h hK e
  have hS := tableSource_grown h hK e
  have hm : (proveCommitLoc.msg (sJ d), 8 * (zs 2).length) ∈ σ'.live := by
    rw [show proveCommitLoc.msg (sJ d) = 0x50000 from
      (congrArg (BitVec.ofNat 64) (frameWord_J h hK (o := 1832) (by decide +kernel))).trans msgP]
    exact hb
  obtain ⟨h1, ⟨-, -, h2, h3⟩, -⟩ := commit_bounds (S0 := 4832) (le_refl _)
  rw [← commitStack_SJ] at hC hS
  rw [← gatheredJt_eq] at hS
  exact ⟨hC, hm, hS, commitEntry_of_sources hC hm (le_refl _) hS sinkSlot_apart, h2, h3, h1 (by decide +kernel)⟩

end

/-! ## One thread -/

/-- The stack below the frame. -/
def stkE : Ent := (rspO - BitVec.ofNat 64 SJ, SJ, z SJ)

/-- `σ` with the message's block live. -/
def σ1 : RtState := ⟨fun _ ↦ False, [(0x50000, 16), (0x61000, 8), (0x4000, 640), (0x5000, 24)], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- `dm` with the stack below the frame. -/
def dm1 : DataMem := storeAll dm [stkE]

theorem grown1 : Grown [(rspO - BitVec.ofNat 64 SJ, SJ)] dm1 :=
  grown_storeAll (ov := [stkE]) (fun e he ↦ by rw [List.mem_singleton.mp he]; exact List.length_replicate)
    (show LayOk [(rspO - BitVec.ofNat 64 SJ, SJ)] by decide +kernel)
    (show ∀ r ∈ [(rspO - BitVec.ofNat 64 SJ, SJ)], r.1.toNat + r.2 ≤ 2 ^ 62 by decide +kernel)
    (List.mem_singleton_self _)

theorem read1 : Num readR [(rspO - BitVec.ofNat 64 SJ, SJ)] := by decide +kernel

/-- A byte the ready pool reads is in the pool's memory, a static or the scratch's cell. -/
theorem poolReads_in {q : BitVec 64} (h : PoolReads 0x4000 0x5000 1 0x6000 scr.tbs scr.off dm q) :
    InRegions (poolLay ++ staticLay ++ [(sc, 40)]) q := by
  rcases h with h | ⟨i, -, h⟩
  · exact inRegions_append_left (dispatchReads_in h)
  · refine inRegions_append_right ⟨_, List.mem_singleton_self _, ?_⟩
    rwa [show scratchCell (scr.tbs i) scr.off = sc from (show scratchCell sc 0 = sc by decide +kernel)] at h

theorem agree1 {q : BitVec 64} (h : PoolReads 0x4000 0x5000 1 0x6000 scr.tbs scr.off dm q) :
    dm1.get? q = dm.get? q :=
  grown1.same q (Num.sub (A := poolLay ++ staticLay ++ [(sc, 40)]) (by decide +kernel) (fun _ h ↦ h) (fun _ h ↦ h) q
    (poolReads_in h))

theorem poolReady1 : PoolReady σ1 1 0x4000 0x5000 0x6000 scr dm1 :=
  PoolReady.of_agree_lines poolReady grown1.kept (fun _ hq _ ↦ agree1 hq) (fun _ _ h ↦ absurd h (Nat.lt_irrefl 0))
    (fun _ hb _ ↦ List.mem_cons_of_mem _ hb) fun _ _ h ↦ h.elim

/-- With one thread a dispatch reads no byte of the pool. -/
theorem poolMem1 {q : BitVec 64} (h : PoolMem 0x4000 0x5000 1 dm1 q) : InRegions poolLay q :=
  absurd h.1 (by decide)

theorem env1 : Env dm1 σ1 1 0x4000 0x5000 scr poolLay where
  own _ h := h
  mapped b hb := by
    refine grown1.map ?_
    simp only [σ1, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact mapped_of (hold 50 (by decide +kernel)) 16 (by decide +kernel)
    · exact mapped_of (hold 99 (by decide +kernel)) 8 (by decide +kernel)
    · exact mapped_of (hold 5 (by decide +kernel)) 640 (by decide +kernel)
    · exact mapped_of (hold 6 (by decide +kernel)) 24 (by decide +kernel)
  size := by decide +kernel
  disj := by decide +kernel
  off := by decide +kernel
  ready := poolReady1
  tb := rfl
  scOff := rfl
  mem _ := poolMem1
  plGot := by decide +kernel
  plStatic := by decide +kernel
  plAll := by decide +kernel
  scAll := by decide +kernel

/-- **`commit_keeping`'s entry is satisfiable with one thread**: one state meets `CommitPre` and `CommitEntry` with
`commitStack 4832` bytes of stack, the message in a live block, the jump table as its caller has it. -/
theorem commit_sat_one :
    CommitPre rt (commitStack 4832) σ1 1 0x4000 0x5000 0x6000 scr proveCommitLoc (zs 2) (sJ dm1) ∧
      (proveCommitLoc.msg (sJ dm1), 8 * (zs 2).length) ∈ σ1.live ∧
      TableSource gatheredJt 0x6000 (commitStack 4832) σ1 1 0x4000 0x5000 scr (sJ dm1) ∧
      CommitEntry proveCommitLoc gatheredJt 0x6000 (commitStack 4832) σ1 1 0x4000 0x5000 scr (zs 2) (sJ dm1) ∧
      TransformFits (transformStack 4832) (absorbStack 4832) ∧ transformStack 4832 + 8 ≤ commitStack 4832 ∧
      commitStack 4832 < 46824 :=
  commitSat_grown grown1 read1 env1 (by simp [σ1])

/-! ## Two threads -/

/-- The scratches of two workers: worker `1`'s block of thread-local storage at `0x105000`, no lines. -/
def scr2 : Scratches := ⟨fun i ↦ if i = 0 then sc else 0x105000, 0, fun _ ↦ (0x40, 0)⟩

/-- What two threads change of `dm`: the stack; `TOPOLOGY` with two performance workers; `POOL` holds the pool at
`0x100000`: free locks, no payload, two workers at `0x101000`; worker `0`, the dispatcher, not started (its `Once` word
`1`); worker `1` started, its thread's block at `0x104000` (the counts `1` and `1`, the parker word `0`); worker `1`'s
`SCRATCH` as `.tdata` holds it. -/
def ov2 : List Ent := [stkE, (0x2000, 8, w 2), (0x3000, 8, w 0x100000),
  (0x100000, 640, z 576 ++ w 0x101000 ++ w 2 ++ z 48),
  (0x101000, 48, z 8 ++ [1, 0, 0, 0] ++ z 12 ++ w 0x104000 ++ z 16), (0x104000, 48, w 1 ++ w 1 ++ z 32),
  (0x105000, 40, z 16 ++ w 0x40 ++ z 8 ++ [1, 0, 0, 0, 0, 0, 0, 0])]

/-- Their regions. -/
def ovLay2 : List (BitVec 64 × Nat) := [(rspO - BitVec.ofNat 64 SJ, SJ), (0x2000, 8), (0x3000, 8), (0x100000, 640),
  (0x101000, 48), (0x104000, 48), (0x105000, 40)]

/-- The pool's memory: the `Pool`, the workers' array, worker `1`'s parker word. -/
def poolLay2 : List (BitVec 64 × Nat) := [(0x100000, 640), (0x101000, 48), (0x104028, 4)]

/-- The live blocks with two threads: the message's, the proof's, the pool's three. -/
def σ2 : RtState := ⟨fun _ ↦ False, [(0x50000, 16), (0x61000, 8), (0x100000, 640), (0x101000, 48), (0x104000, 48)], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The memory with two threads. -/
def dm2 : DataMem := storeAll dm ov2

theorem len2 : ∀ e ∈ ov2, e.2.2.length = e.2.1 := by
  intro e he
  simp only [ov2, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.length_replicate
  all_goals simp [NativeRustc.length_wordBytes]

theorem layOk2 : LayOk ovLay2 := by decide +kernel

theorem grown2 : Grown ovLay2 dm2 :=
  grown_storeAll (ov := ov2) len2 layOk2 (show ∀ r ∈ ovLay2, r.1.toNat + r.2 ≤ 2 ^ 62 by decide +kernel)
    List.mem_cons_self

theorem read2 : Num readR ovLay2 := by decide +kernel

/-- A written region holds its bytes. -/
theorem hold2 {a : BitVec 64} {n : Nat} {bs : List UInt8} (h : (a, n, bs) ∈ ov2) : HoldsAt dm2 a bs :=
  holdsAt_storeAll ov2 dm len2 layOk2 _ h

theorem holdPool : HoldsAt dm2 0x100000 (z 576 ++ w 0x101000 ++ w 2 ++ z 48) := hold2 (n := 640) (by simp [ov2])
theorem holdWorkers : HoldsAt dm2 0x101000 (z 8 ++ [1, 0, 0, 0] ++ z 12 ++ w 0x104000 ++ z 16) :=
  hold2 (n := 48) (by simp [ov2])
theorem holdThread : HoldsAt dm2 0x104000 (w 1 ++ w 1 ++ z 32) := hold2 (n := 48) (by simp [ov2])
theorem holdCell : HoldsAt dm2 0x105000 (z 16 ++ w 0x40 ++ z 8 ++ [1, 0, 0, 0, 0, 0, 0, 0]) :=
  hold2 (n := 40) (by simp [ov2])

/-- A word of a region that holds `bs`. -/
theorem wordAt_hold {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : HoldsAt d a bs) (j n v : Nat)
    (hn : j + n ≤ bs.length) (hv : ((List.range n).map fun i ↦ (bs.getD (j + i) 0).toNat * 256 ^ i).sum = v) :
    ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 j) n v :=
  ⟨mapped_at h j n hn, (wordOf_at h j n hn).trans hv⟩

/-- Worker `1`'s thread's block. -/
theorem thread2 : threadOf dm2 0x101000 1 = 0x104000 := by
  show BitVec.ofNat 64 (wordOf dm2 (0x101000 + BitVec.ofNat 64 24) 8) = _
  rw [(wordAt_hold holdWorkers 24 8 0x104000 (by decide +kernel) (by decide +kernel)).2]
  rfl

/-- Only worker `1` is started. -/
theorem started2 {i : Nat} (hi : i < 2) (h : ProverAsm.Runtime.WordAt dm2 (onceAddr 0x101000 i) 4 0) : i = 1 := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact absurd ((wordAt_hold holdWorkers 8 4 1 (by decide +kernel) (by decide +kernel)).2.symm.trans h.2)
      (by decide +kernel)
  · rfl

theorem poolMem2 {q : BitVec 64} (h : PoolMem 0x100000 0x101000 2 dm2 q) : InRegions poolLay2 q := by
  rcases h with ⟨-, h | h | ⟨i, hi, ho, h⟩⟩
  · exact ⟨_, List.mem_cons_self, h⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
  · obtain rfl := started2 hi ho
    refine ⟨(0x104028, 4), by simp [poolLay2], ?_⟩
    have h' : InRange (threadOf dm2 0x101000 1 + BitVec.ofNat 64 threadParker) 4 q := h
    rw [thread2] at h'
    exact h'

/-- What `dm2` keeps of `dm`'s statics and of worker `0`'s cell. -/
def oldLay : List (BitVec 64 × Nat) := [(0x2008, 12), (0x3008, 4), (0x6000, 16), (sc, 40)]

theorem old2 : Num oldLay ovLay2 := by decide +kernel

theorem topology2 : TopologyAt 2 dm2 := by
  obtain ⟨p, f, h1, h2, h3, h4, -⟩ := poolReady.1.1
  have hp : p = 1 := by
    have := h1.2
    rw [addr_topology] at this
    exact this.symm.trans ((word0 0 (by decide +kernel) 8 (by decide +kernel)).trans (by decide +kernel))
  have ag := grown2.ag old2 (a := 0x2008) (n := 12) (by simp [oldLay])
  rw [addr_topology] at h2 h3
  refine ⟨2, f, ?_, ?_, ?_, by omega, by decide +kernel⟩ <;> rw [addr_topology]
  · have := wordAt_hold (hold2 (a := 0x2000) (n := 8) (bs := w 2) (by simp [ov2])) 0 8 2 (by decide +kernel)
      (by decide +kernel)
    rwa [show (0x2000 : BitVec 64) + BitVec.ofNat 64 0 = 0x2000 by decide] at this
  · rw [show (0x2000 : BitVec 64) + 8#64 = 0x2008 by decide] at h2 ⊢
    exact h2.of_agree fun i hi ↦ ag i (by omega)
  · rw [show (0x2000 : BitVec 64) + 16#64 = 0x2008 + BitVec.ofNat 64 8 by decide] at h3 ⊢
    exact h3.of_agree (ag_sub ag (by decide +kernel))

theorem poolAt2 : PoolAt 0x100000 0x101000 2 dm2 := by
  have hp := mapped_of holdPool 640 (by decide +kernel)
  have hw := mapped_of holdWorkers 48 (by decide +kernel)
  unfold PoolAt
  rw [addr_pool]
  refine ⟨?_, ?_, hp, noWrap_of (by decide +kernel), wordAt_hold holdPool 536 5 0 (by decide +kernel)
    (by decide +kernel),
    wordAt_hold holdPool 544 5 0 (by decide +kernel) (by decide +kernel), wordAt_hold holdPool 552 8 0
    (by decide +kernel) (by decide +kernel),
    wordAt_hold holdPool 576 8 _ (by decide +kernel) (by decide +kernel), wordAt_hold holdPool 584 8 _
    (by decide +kernel) (by decide +kernel), hw,
    noWrap_of (by decide +kernel), fun q hq ↦ ?_, ?_⟩
  · have := wordAt_hold (hold2 (a := 0x3000) (n := 8) (bs := w 0x100000) (by simp [ov2])) 0 8 0x100000
      (by decide +kernel)
      (by decide +kernel)
    rwa [show (0x3000 : BitVec 64) + BitVec.ofNat 64 0 = 0x3000 by decide] at this
  · have h2 : ProverAsm.Runtime.WordAt dm 0x3008 4 0 :=
      ⟨mapped_of (hold 4 (by decide +kernel)) 4 (by decide +kernel),
        (word0 4 (by decide +kernel) 4 (by decide +kernel)).trans (by decide +kernel)⟩
    rw [show (0x3000 : BitVec 64) + 8#64 = 0x3008 by decide]
    exact h2.of_agree (grown2.ag old2 (by simp [oldLay]))
  · obtain ⟨r, hr, hin⟩ := poolMem2 hq
    simp only [poolLay2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact mapped_inRange hp hin
    · exact mapped_inRange hw hin
    · exact mapped_inRange (show Mapped dm2 0x104028 4 from mapped_at holdThread 40 4 (by decide +kernel)) hin
  · have hn := poolReady.1.2.2.2.2.2.2.2.2
    unfold NoPanic at hn ⊢
    rw [show addrOf globalPanicCountLabel = (0x6000 : BitVec 64) + BitVec.ofNat 64 8 by decide] at hn ⊢
    exact hn.of_agree (ag_sub (grown2.ag old2 (a := 0x6000) (n := 16) (by simp [oldLay])) (by decide +kernel))

theorem poolPre2 : PoolPre 0x100000 0x101000 2 (scr2.tbs 0 + addrOf inTaskDtpoffLabel) 0x6000 σ2 dm2 where
  pool := poolAt2
  workers := by unfold Apart; decide +kernel
  statics q hq := by
    have hs := Num.sub (A := poolLay2) (B := staticLay) (by decide +kernel) (fun _ h ↦ h) (fun _ h ↦ h) q (poolMem2 hq)
    refine ⟨fun h ↦ hs (statics_in addr_topology addr_pool addr_panic ?_),
      fun h ↦ hs (statics_in addr_topology addr_pool addr_panic (.inr (.inr (.inr h))))⟩
    unfold DispatchStatics at h
    tauto
  itApart h := by
    have he : scr2.tbs 0 + addrOf inTaskDtpoffLabel = (0x37100 : BitVec 64) := by decide +kernel
    rw [he] at h
    exact Num.sub (A := poolLay2) (B := [(0x37100, 1)]) (by decide +kernel) (fun _ h ↦ h) (fun _ h ↦ h) _ (poolMem2 h)
      ⟨_, List.mem_singleton_self _, by unfold InRange; decide +kernel⟩
  cellApart i hi h :=
    Num.sub (A := poolLay2) (B := [(0x6000, 8)]) (by decide +kernel) (fun _ h ↦ h) (fun _ h ↦ h) _ (poolMem2 h)
      ⟨_, List.mem_singleton_self _, inRange_off hi⟩
  own _ _ h := h
  got l hl i hi h := by
    obtain ⟨r, hr, hin⟩ := poolMem2 h
    obtain ⟨h1, h2⟩ := (show ∀ r ∈ poolLay2, 0 + 104 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64 by decide +kernel) r hr
    exact gotApart_at gotAddr_dm h2 (by decide +kernel) (.inl h1) l hl i hi hin
  parker i hi ho := by
    obtain rfl := started2 hi ho
    have : parkerOf dm2 0x101000 1 = 0x104028 := by
      show threadOf dm2 0x101000 1 + BitVec.ofNat 64 threadParker = _
      rw [thread2]
      decide +kernel
    rw [this]
    exact ⟨noWrap_of (by decide +kernel), by unfold InRange; decide +kernel⟩

/-- Worker `1`'s scratch, as a thread starts with it. -/
theorem scratch2 : ScratchAt dm2 0x105000 (0x40, 0) := by
  refine ⟨?_, wordAt_hold holdCell 8 8 0 (by decide +kernel) (by decide +kernel), wordAt_hold holdCell 16 8 _
    (by decide +kernel) (by decide +kernel),
    ⟨0, wordAt_hold holdCell 24 8 0 (by decide +kernel) (by decide +kernel), le_refl _⟩,
    ⟨1, wordAt_hold holdCell 32 1 1 (by decide +kernel) (by decide +kernel), .inr rfl⟩, by decide +kernel, noWrap_of
    (by decide +kernel),
    fun _ h ↦ absurd h (Nat.not_lt_zero _), mapped_of holdCell 40 (by decide +kernel), noWrap_of (by decide +kernel)⟩
  have := wordAt_hold holdCell 0 8 0 (by decide +kernel) (by decide +kernel)
  rwa [show (0x105000 : BitVec 64) + BitVec.ofNat 64 0 = 0x105000 by decide] at this

theorem tlsScratch2 : TlsScratch σ2 2 scr2.tbs scr2.off scr2.lines dm2 := by
  have h0 : ScratchAt dm2 (scratchCell (scr2.tbs 0) scr2.off) (0x40, 0) := by
    obtain ⟨a1, a2, a3, ⟨n, a4, a5⟩, ⟨s, a6, a7⟩, a8, a9, -, a11, a12⟩ := scratchAt_dm
    have hc : scratchCell sc 0 = sc := by decide +kernel
    rw [show scratchCell (scr2.tbs 0) scr2.off = sc by decide]
    rw [hc] at a1 a2 a3 a4 a6 a11 a12
    have ag := grown2.ag old2 (a := sc) (n := 40) (by simp [oldLay])
    exact ⟨a1.of_agree fun i hi ↦ ag i (by omega), a2.of_agree (ag_sub ag (by decide +kernel)),
      a3.of_agree (ag_sub ag (by decide +kernel)), ⟨n, a4.of_agree (ag_sub ag (by decide +kernel)), a5⟩,
      ⟨s, a6.of_agree (ag_sub ag (by decide +kernel)), a7⟩, a8, a9, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      grown2.map a11, a12⟩
  have hap : ∀ i < 2, ∀ j < 2, i ≠ j → RegionsApart [(scratchCell (scr2.tbs i) scr2.off, 40)]
      [(scratchCell (scr2.tbs j) scr2.off, 40)] := fun i hi j hj hij ↦
    regionsApart_of _ _ ((show ∀ i < 2, ∀ j < 2, (i = j ∨ Num [(scratchCell (scr2.tbs i) scr2.off, 40)]
      [(scratchCell (scr2.tbs j) scr2.off, 40)]) by decide +kernel) i hi j hj |>.resolve_left hij)
  have hno : ∀ {p : BitVec 64}, ¬ InRange (0x40#64) (lineBytes * 0) p := fun h ↦ absurd h (Nat.not_lt_zero _)
  intro i hi
  refine ⟨?_, fun h ↦ absurd h (Nat.lt_irrefl 0), fun j hj hij p hp hq ↦ ?_, fun p _ ↦ ⟨fun h ↦ h, hno⟩⟩
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h0
    · rw [show scratchCell (scr2.tbs 1) scr2.off = 0x105000 by decide]
      exact scratch2
  · exact hap i hi j hj hij p ⟨_, List.mem_singleton_self _, hp.resolve_right hno⟩
      ⟨_, List.mem_singleton_self _, hq.resolve_right hno⟩

/-- Both cells are apart from the GOT. -/
theorem cellsGot2 : CellsGot 2 scr2.tbs scr2.off := fun i hi ↦ by
  obtain ⟨h1, h2⟩ := (show ∀ i < 2, (scratchCell (scr2.tbs i) scr2.off).toNat + scratchCellBytes ≤ 2 ^ 64 ∧
      0 + 104 ≤ (scratchCell (scr2.tbs i) scr2.off).toNat by decide +kernel) i hi
  exact gotApart_at gotAddr_dm h1 (by decide +kernel) (.inl h2)

theorem poolReady2 : PoolReady σ2 2 0x100000 0x101000 0x6000 scr2 dm2 := by
  obtain ⟨⟨-, -, ⟨w0, hw, hlt⟩, -, hc, hn, -, -, -⟩, -⟩ := poolReady
  have hpool := poolAt2
  have hm : Mapped dm2 (addrOf poolLabel) poolStaticBytes := fun i hi ↦ by
    by_cases h : i < 8
    · exact hpool.1.1 i h
    · have := hpool.2.1.1 (i - 8) (by simp only [poolStaticBytes] at hi; omega)
      rwa [show addrOf poolLabel + 8#64 = addrOf poolLabel + BitVec.ofNat 64 8 from rfl, add_ofNat_add,
        Nat.add_sub_cancel' (by omega)] at this
  refine ⟨⟨topology2, fun _ ↦ poolPre2, ⟨w0, hw.of_agree fun i hi ↦ grown2.ag old2 (a := 0x6000) (n := 16)
    (by simp [oldLay]) i (by omega), by omega⟩, tlsScratch2, hc, hn, fun _ ↦ ⟨by simp [σ2, poolBytes],
    by simp [σ2, workerBytes], fun i hi ho ↦ ?_⟩, hm, hpool.2.2.2.2.2.2.2.2.2.2.2.2⟩, cellsGot2⟩
  obtain rfl := started2 hi ho
  rw [thread2]
  exact ⟨by simp [σ2, threadBytes], by decide +kernel⟩

theorem env2 : Env dm2 σ2 2 0x100000 0x101000 scr2 poolLay2 where
  own _ h := h
  mapped b hb := by
    simp only [σ2, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact grown2.map (mapped_of (hold 50 (by decide +kernel)) 16 (by decide +kernel))
    · exact grown2.map (mapped_of (hold 99 (by decide +kernel)) 8 (by decide +kernel))
    · exact mapped_of holdPool 640 (by decide +kernel)
    · exact mapped_of holdWorkers 48 (by decide +kernel)
    · exact mapped_of holdThread 48 (by decide +kernel)
  size := by decide +kernel
  disj := by decide +kernel
  off := by decide +kernel
  ready := poolReady2
  tb := rfl
  scOff := rfl
  mem _ := poolMem2
  plGot := by decide +kernel
  plStatic := by decide +kernel
  plAll := by decide +kernel
  scAll := by decide +kernel

/-- **`commit_keeping`'s entry is satisfiable with two threads**: as `commit_sat_one`, on a stated
pool between two dispatches, worker `1` started. -/
theorem commit_sat_two :
    CommitPre rt (commitStack 4832) σ2 2 0x100000 0x101000 0x6000 scr2 proveCommitLoc (zs 2) (sJ dm2) ∧
      (proveCommitLoc.msg (sJ dm2), 8 * (zs 2).length) ∈ σ2.live ∧
      TableSource gatheredJt 0x6000 (commitStack 4832) σ2 2 0x100000 0x101000 scr2 (sJ dm2) ∧
      CommitEntry proveCommitLoc gatheredJt 0x6000 (commitStack 4832) σ2 2 0x100000 0x101000 scr2 (zs 2) (sJ dm2) ∧
      TransformFits (transformStack 4832) (absorbStack 4832) ∧ transformStack 4832 + 8 ≤ commitStack 4832 ∧
      commitStack 4832 < 46824 :=
  commitSat_grown grown2 read2 env2 (by simp [σ2])

#guard_axioms commit_sat_one
#guard_axioms commit_sat_two

end ProverAsm.Witness.Commit
