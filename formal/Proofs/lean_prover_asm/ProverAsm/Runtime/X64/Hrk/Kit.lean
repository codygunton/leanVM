module

public import ProverAsm.Runtime.X64.Hrk.Contract
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Runtime.Word
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.At

/-!
# The runtime's state along `hashmap_random_keys`

`Run rt σ σ' W m m'`: a stretch of the code from `m` in the runtime's state `σ` to `m'` in `σ'`, whose writes are in
`W`: what `RtPost` says but for the registers, with nothing given to the runtime (`NoGift`), its live blocks
unchanged and the hole left alone. A callee's return is one (`Run.of_post`), a walk is one (`Run.of_writes`), and
stretches chain (`Run.trans`). `Quiet` is a stretch that leaves the runtime's bytes. At a call a `Run` gives the
callee's precondition (`Run.rtPre`), at the function's return the function's `RtPost` (`Run.post`).

`wfRo_split`: the environment of a walk whose regions are the written ones, pairwise apart, then the read-only
ones, apart from those. `walk_run`: a walk's leaves with what each keeps of memory.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome isNone_of_kept)

public section

/-! ## Bytes -/

/-- A byte of a range is an offset in it. -/
theorem inRange_off {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ i < n, p = a + BitVec.ofNat 64 i :=
  ⟨(p - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- The `i`th byte of a range that does not wrap around is in it. -/
theorem inRange_at {a : BitVec 64} {n i : Nat} (hn : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at hn
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- Two ranges with no byte in common are apart. -/
theorem apart_of_off {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h : ∀ i < n, ¬ InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  by_cases hle : a.toNat ≤ b.toNat
  · refine h (b.toNat - a.toNat) (by omega) ?_
    rw [Sym.inRange_iff hb, toNat_add_of_lt (by omega)]
    omega
  · refine h 0 hn ?_
    rw [Sym.inRange_iff hb, toNat_add_of_lt (by omega)]
    omega

/-- A byte of a range is not in a range apart from it. -/
theorem not_inRange_of_apart {a b p : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (h : Apart a n b k) (hp : InRange a n p) : ¬ InRange b k p := fun hq ↦ by
  rw [Sym.inRange_iff ha] at hp
  rw [Sym.inRange_iff hb] at hq
  unfold Apart at h
  omega

/-- A load of a word of the environment's memory. -/
theorem load_word {env : Env} {r off n v : Nat} {a : BitVec 64} (ha : env.base r + BitVec.ofNat 64 off = a)
    (h : WordAt env.mem0 a n v) : env.load r off n = BitVec.ofNat 64 v := by
  rw [← h.2, ← ha, Env.load, ofBytes_natCast, BitVec.ofInt_natCast, LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- A symbolic load's value. -/
theorem load_eval [Kraken.Labels] {env : Env} {r off n v : Nat} {a : BitVec 64}
    (ha : env.base r + BitVec.ofNat 64 off = a) (h : WordAt env.mem0 a n v) :
    (Sym.load r off n).eval env = BitVec.ofNat 64 v := by
  simp only [Sym.eval]
  exact load_word ha h

/-- A symbolic load of a saved register. -/
theorem load_reg [Kraken.Labels] {env : Env} {r off : Nat} {a x : BitVec 64}
    (ha : env.base r + BitVec.ofNat 64 off = a) (h : WordAt env.mem0 a 8 x.toNat) :
    (Sym.load r off 8).eval env = x := by
  rw [load_eval ha h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A register the return pops: its load's value. -/
theorem popped [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {l : List (Reg64 × Nat)} (hl : AllOf (fun q ↦ S.reg q.1 = some (.load 0 q.2 8)) l) {f : Reg64 → BitVec 64}
    (h : ∀ q ∈ l, (Sym.load 0 q.2 8).eval env = f q.1) : ∀ q ∈ l, m.regs.get64 q.1 = f q.1 := fun q hq ↦ by
  have h1 : S.reg q.1 = some (.load 0 q.2 8) :=
    mem_of_allOf (P := fun q : Reg64 × Nat ↦ S.reg q.1 = some (.load 0 q.2 8)) hl hq
  rw [hm.regs q.1 _ h1]
  exact h q hq

/-- A word holds its number. -/
theorem wordAt_self {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) : WordAt d a n (wordOf d a n) :=
  ⟨h, rfl⟩

/-- A word of a changed memory, from a write's bytes. -/
theorem wordAt_of_bytes {d : DataMem} {a x : BitVec 64} {n : Nat} (hn : x.toNat < 256 ^ n)
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : WordAt d a n x.toNat :=
  wordAt_of_digits hn fun i hi ↦ by rw [h i hi, byteOf, Nat.pow_mul]

/-- The bytes of a word, as a walk's state names them. -/
theorem _root_.ProverAsm.Runtime.WordAt.bytes {d : DataMem} {b x : BitVec 64} {o n : Nat}
    (h : WordAt d (b + BitVec.ofNat 64 o) n x.toNat) :
    ∀ i < n, d.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf x i) := fun i hi ↦ by
  rw [← addr_add, h.byte hi, byteOf, Nat.pow_mul]

/-- The word a walk leaves where it wrote `v`. -/
theorem word_written [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o n : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i)) (hv : (v.eval env).toNat < 256 ^ n) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n (v.eval env).toNat :=
  wordAt_of_bytes hv fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simpa only [List.getElem_map, List.getElem_range] using this

/-- A word that a write misses. -/
theorem _root_.ProverAsm.Runtime.WordAt.of_off {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {n v : Nat}
    (h : WordAt d a n v)
    (hs : SameOutside d d' R) (hR : ∀ i < n, ¬ R (a + BitVec.ofNat 64 i)) : WordAt d' a n v :=
  h.of_agree fun i hi ↦ hs _ (hR i hi)

/-! ## The runtime along a run -/

/-- **A stretch of the code** from `m` in the runtime's state `σ` to `m'` in `σ'`, its writes in `W`. -/
structure Run [Kraken.Labels] (rt : Runtime) (σ σ' : RtState) (W : BitVec 64 → Prop) (m m' : MachineData) :
    Prop where
  kept : Kept m.dmem m'.dmem
  inv : rt.Inv σ' m'.dmem
  live : LiveApart σ' m'.dmem
  same : SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ W p ∨ (m.dmem.get? p).isNone)
  gift : NoGift σ σ' m
  got : GotSlots σ' m'.dmem
  liveEq : σ'.live = σ.live
  hole : HoleKept m m'
  thr : SameThreads σ σ'

section
variable [Kraken.Labels] {rt : Runtime} {σ σ' σ1 σ2 : RtState} {W W' G : BitVec 64 → Prop}
  {m m' m0 m1 m2 : MachineData} {S : Nat}

theorem Run.rtAt (h : Run rt σ σ' W m m') : RtAt rt σ' m'.dmem := ⟨h.inv, h.live, h.got⟩

/-- No step. -/
theorem Run.refl (h : RtPre rt S σ m) : Run rt σ σ W m m :=
  ⟨fun _ h ↦ h, h.2.1, h.2.2.1, fun _ _ ↦ rfl, fun _ h ↦ .inl h, h.2.2.2.2.1, rfl, HoleKept.refl m, rfl, rfl⟩

/-- A callee's return. -/
theorem Run.of_post (h : RtPost rt S σ σ' G m m') (hg : NoGift σ σ' m) (hl : σ'.live = σ.live)
    (hh : HoleKept m m') (hW : ∀ p, scratch m S p ∨ G p → W p) : Run rt σ σ' W m m' where
  kept := h.1.2
  inv := h.2.1
  live := h.2.2.1
  same := fun p hp ↦ h.2.2.2.1 p fun h' ↦ hp (by
    rcases h' with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl (hW p (.inl h')))
    · exact .inr (.inl (hW p (.inr h')))
    · exact .inr (.inr h'))
  gift := hg
  got := h.got
  liveEq := hl
  hole := hh
  thr := h.threads

/-- The code's own writes, in data memory that is not the runtime's. -/
theorem Run.of_writes (h : RtAt rt σ m.dmem) (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W)
    (hown : ∀ p, W p → ¬ σ.own p) (hmap : ∀ p, W p → (m.dmem.get? p).isSome)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : Run rt σ σ W m m' where
  kept := hk
  inv := rt.inv_frame σ _ _ h.1 fun p hp ↦ hw p fun h ↦ hown p h hp
  live := LiveApart.of_kept h.2.1 hk
  same := fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h))
  gift := fun _ hp ↦ .inl hp
  got := GotSlots.of_sameOutside h.2.2 hw hgot
  liveEq := rfl
  hole := HoleKept.of_sameOutside hw hmap
  thr := ⟨rfl, rfl⟩

theorem Run.trans (h1 : Run rt σ σ1 W m m1) (h2 : Run rt σ1 σ2 W m1 m2) : Run rt σ σ2 W m m2 where
  kept := fun p hp ↦ h2.kept p (h1.kept p hp)
  inv := h2.inv
  live := h2.live
  same := fun p hp ↦ (h2.same p fun h ↦ hp (by
    rcases h with h | h | h
    · exact (h1.gift p h).imp id .inr
    · exact .inr (.inl h)
    · exact .inr (.inr (isNone_of_kept h1.kept h)))).trans (h1.same p hp)
  gift := fun p hp ↦ (h2.gift p hp).elim (h1.gift p) fun h ↦ .inr (isNone_of_kept h1.kept h)
  got := h2.got
  liveEq := h2.liveEq.trans h1.liveEq
  hole := h1.hole.trans h2.hole
  thr := ⟨h2.thr.1.trans h1.thr.1, h2.thr.2.trans h1.thr.2⟩

theorem Run.mono (h : Run rt σ σ' W m m') (hW : ∀ p, W p → W' p) : Run rt σ σ' W' m m' :=
  { h with same := fun p hp ↦ h.same p fun h' ↦ hp (h'.imp id fun h' ↦ h'.imp (hW p) id) }

/-- A state with the same memory. -/
theorem Run.congr (h : Run rt σ σ' W m m1) (hd : m2.dmem = m1.dmem) : Run rt σ σ' W m m2 where
  kept := by rw [hd]; exact h.kept
  inv := by rw [hd]; exact h.inv
  live := by rw [hd]; exact h.live
  same := by rw [hd]; exact h.same
  gift := h.gift
  got := by rw [hd]; exact h.got
  liveEq := h.liveEq
  hole := fun p hp hn ↦ by rw [hd]; exact h.hole p hp hn
  thr := h.thr

/-- A byte of the caller's that the run does not write. -/
theorem Run.get_eq (h : Run rt σ σ' W m m') {p : BitVec 64} (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p)
    (hw : ¬ W p) : m'.dmem.get? p = m.dmem.get? p :=
  h.same p fun h' ↦ h'.elim ho fun h' ↦ h'.elim hw (not_isNone_of_isSome hm)

/-- A byte of the caller's stays the caller's. -/
theorem Run.not_own (h : Run rt σ σ' W m m') {p : BitVec 64} (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p) :
    ¬ σ'.own p := fun hp ↦ (h.gift p hp).elim ho (not_isNone_of_isSome hm)

/-- A word of the caller's that the run does not write. -/
theorem Run.word (h : Run rt σ σ' W m m') {a : BitVec 64} {n v : Nat} (hw : WordAt m.dmem a n v)
    (ho : ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i)) (hn : ∀ i < n, ¬ W (a + BitVec.ofNat 64 i)) :
    WordAt m'.dmem a n v :=
  hw.of_agree fun i hi ↦ h.get_eq (hw.1 i hi) (ho i hi) (hn i hi)

omit [Kraken.Labels] in
/-- The stack of a state whose RSP is `j` bytes lower lies in the entry's. -/
theorem scratchRet_down {j S' : Nat} (h0 : StackOk m0 S) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j)
    (hj : j + S' ≤ S) {p : BitVec 64} (hp : scratchRet m S' p) : scratchRet m0 S p := by
  have h1 := h0.1
  have h2 := h0.2.1
  have hn : (rspOf m).toNat = (rspOf m0).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  rw [scratchRet_iff (by omega) (by omega), hn] at hp
  rw [scratchRet_iff h1 h2]
  omega

/-- **The runtime's precondition at a call**: RSP `j` bytes below the entry's, `S'` bytes of stack left. -/
theorem Run.rtPre {j S' : Nat} (h0 : RtPre rt S σ m0) (h : Run rt σ σ' W m0 m)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S) : RtPre rt S' σ' m := by
  have h1 := h0.1.1
  have h2 := h0.1.2.1
  have hn : (rspOf m).toNat = (rspOf m0).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  refine ⟨⟨by omega, by omega, fun i hi ↦ h.kept _ (stackOk_mapped h0.1 (scratchRet_down h0.1 hr hj ?_))⟩,
    h.inv, h.live, fun p hp ↦ ?_, h.got, fun l hl i hi hp ↦ h0.2.2.2.2.2 l hl i hi (scratchRet_down h0.1 hr hj hp)⟩
  · unfold scratchRet InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · have hp0 := scratchRet_down h0.1 hr hj hp
    exact h.not_own (stackOk_mapped h0.1 hp0) (h0.2.2.2.1 p hp0)

/-- **The function's return**: its writes on its scratch stack and in `G`. -/
theorem Run.post (h : Run rt σ σ' W m m') (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hW : ∀ p, W p → scratch m S p ∨ G p) : RtPost rt S σ σ' G m m' :=
  ⟨⟨hs, h.kept⟩, h.inv, h.live, fun p hp ↦ h.same p fun h' ↦ hp (by
    rcases h' with h' | h' | h'
    · exact .inl h'
    · exact (hW p h').elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h'))), fun p hp ↦ (h.gift p hp).imp id .inl, h.got, h.thr⟩

end

/-- **The runtime's own bytes unchanged**: a stretch with no call into the runtime but one that writes nothing of
it. A bound on the retried results (`Retries`) holds after it. -/
@[expose] def Quiet (σ : RtState) (m m' : MachineData) : Prop := ∀ p, σ.own p → m'.dmem.get? p = m.dmem.get? p

theorem Quiet.trans {σ : RtState} {m m1 m2 : MachineData} (h1 : Quiet σ m m1) (h2 : Quiet σ m1 m2) : Quiet σ m m2 :=
  fun p hp ↦ (h2 p hp).trans (h1 p hp)

theorem Quiet.of_same {σ : RtState} {m m' : MachineData} {W : BitVec 64 → Prop} (h : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → ¬ σ.own p) : Quiet σ m m' := fun p hp ↦ h p fun hw ↦ hW p hw hp

theorem Quiet.left {rt : Runtime} {R : Retries rt} {σ : RtState} {m m' : MachineData} {n : Nat} (h : Quiet σ m m')
    (hl : R.Left σ m.dmem n) : R.Left σ m'.dmem n := R.frame _ _ _ _ hl h

/-- `errno`'s bytes are the runtime's. -/
theorem Quiet.errno {σ : RtState} {m m' : MachineData} {e : BitVec 64} (h : Quiet σ m m')
    (he : ∀ i < 4, σ.own (e + BitVec.ofNat 64 i)) : wordOf m'.dmem e 4 = wordOf m.dmem e 4 :=
  wordOf_congr fun i hi ↦ h _ (he i hi)

/-! ## Walks -/

/-- **The environment of a walk**: its regions are the written ones `Ws`, pairwise apart, then the read-only ones
`Rs`, each apart from those. -/
theorem wfRo_split {env : Env} (Ws Rs : List (BitVec 64 × Nat)) (hr : env.regions = Ws ++ Rs)
    (hro : env.roRegions = List.range' Ws.length Rs.length)
    (hm : ∀ r ∈ Ws ++ Rs, Mapped env.mem0 r.1 r.2 ∧ NoWrap r.1 r.2)
    (hw : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hwr : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2) :
    env.WFRo where
  noWrap r b n hb := (hm (b, n) (hr ▸ List.mem_of_getElem? hb)).2
  mapped r b n hb := (hm (b, n) (hr ▸ List.mem_of_getElem? hb)).1
  disjointOf r r' b b' n n' hr1 hne hb hb' := by
    rw [hr] at hb hb'
    have hlt : r < Ws.length := by
      refine Classical.byContradiction fun hc ↦ hr1 ?_
      obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hb
      rw [List.length_append] at h
      rw [hro, List.mem_range'_1]
      omega
    rw [List.getElem?_append_left hlt] at hb
    obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hb
    by_cases hlt' : r' < Ws.length
    · rw [List.getElem?_append_left hlt'] at hb'
      obtain ⟨_, he'⟩ := List.getElem?_eq_some_iff.mp hb'
      rw [List.pairwise_iff_getElem] at hw
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hw r r' hlt hlt' h
        rw [he, he'] at this
        exact this
      · have := hw r' r hlt' hlt h
        rw [he, he'] at this
        exact this.symm
    · rw [List.getElem?_append_right (by omega)] at hb'
      exact hwr _ (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hb')

/-- **A walk's leaves**, with what each keeps of memory: the mapped bytes, and every byte outside the ranges `lim`
of the walk's regions. -/
theorem walk_run [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat}
    {S : SState} {lv : List Leaf} (hp : NativeRustcX64.Placed code k) (hw : run code jt cuts i S = some lv) {env : Env}
    (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) (lim : List (Nat × Nat × Nat))
    (hlim : ∀ lf ∈ lv, writesWithin lf.S lim = true) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Kept env.mem0 st'.data.dmem →
      SameOutside env.mem0 st'.data.dmem (InLim env lim) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  walk_cases hp hw hwf hret hpc hm fun lf hlf st' h ↦
    cont lf hlf st' h (h.1.kept_ro hwf) (h.1.sameOutside_within hwf (hlim lf hlf))

end

end ProverAsm.Runtime.Hrk
