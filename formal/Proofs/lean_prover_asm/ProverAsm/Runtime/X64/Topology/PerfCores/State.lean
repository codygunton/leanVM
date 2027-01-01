module

public import ProverAsm.Runtime.X64.Topology.KeptOff
public import ProverAsm.Runtime.X64.Topology.Stops
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import ProverAsm.Runtime.X64.Topology.External
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.PerfCores.Contract
public import ProverAsm.Runtime.X64.Topology.PerfCores.WriteKit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `perf_cores`: the state between two walks

`Cr rt S σ0 tb R m0 σ L ex m`: `perf_cores`, entered at `m0` with the runtime at `σ0`, is at `m` with the runtime at `σ`
and holds the live blocks `L`; its frame is in place and holds the words `ex`, each an offset from the frame's base and
a value (`Fr` of `HashSet/Kit.lean`). RSP is `832` below the entry's at a call and `8` above that in the body, so the
slot `n(%rsp)` of the assembly is the offset `n + 8`.

- `Ent`: the entry, and what it says of the memory the code reads or writes: `Ent.wr`, `img_win`, `img_word`, `osf_win`.
- `Cr.step`: a walk, by its leaves. Its writes may be anywhere in the frame but on the words of `ex` that are kept.
- `Cr.callPre`, `Cr.outOk`, `Cr.call`: a call.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- The frame's bytes below the return address: the pushes, the locals and a call's return address. -/
abbrev fsz : Nat := 832

/-- The pushed registers. -/
abbrev pu : List (Reg64 × Nat) :=
  [(.rbx, 784), (.r12, 792), (.r13, 800), (.r14, 808), (.r15, 816), (.rbp, 824)]

/-- **The entry.** -/
structure Ent [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (m0 : MachineData) : Prop where
  call : CallPre rt S σ0 m0
  keys : TopoKeys S σ0 tb m0

/-- What the function may write. -/
def WrC [Kraken.Labels] (S : Nat) (tb : BitVec 64) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 S p ∨ CoreWrites tb m0 p

/-- A byte of the statics that `hashmap_random_keys` leaves valid. -/
def Stat [Kraken.Labels] (p : BitVec 64) : Prop := ∃ r ∈ getrandomStatics, InRange r.1 r.2 p

/-- **The state between two walks**, RSP `d` above the frame's base. -/
structure Cr [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (d : Nat) (σ : RtState) (L : List Blk) (ex : List (Nat × BitVec 64)) (m : MachineData) : Prop where
  body : Body rt σ0 [] (WrC S tb m0) R m0 σ L m
  fr : Fr fsz d ex pu [] m0 m
  rnd : RandomStatics m0.dmem → RandomStatics m.dmem

/-- The offsets of the frame's kept words. -/
def kept (ex : List (Nat × BitVec 64)) : List Nat := ex.map (·.1) ++ pu.map (·.2) ++ [fsz]

/-- The writes `lim` miss the kept words. -/
def missOk (ks : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  ks.all fun o ↦ decide (o ≤ fsz) && lim.all fun q ↦ q.1 != 0 || decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1)

/-- What `perf_cores` reaches: its return, or a stop. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ', Eff rt S σ0 σ' (CoreWrites tb m0) [] [] m0 st.data ∧
    1 ≤ (reg st.data .rax).toNat ∧ (reg st.data .rax).toNat < 2 ^ 64 ∧
    (RandomStatics m0.dmem → RandomStatics st.data.dmem)) ∨ TopoStop st

/-- **What a call's return gives**: the directive after it and the state. -/
def Back [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (ex : List (Nat × BitVec 64)) (j : Nat) (L : List Blk) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + j) ∧ ∃ σ, Cr rt S σ0 tb R m0 8 σ L ex st.data

/-- The kept words of a frame are above a call's return address. -/
abbrev keptOk (ex : List (Nat × BitVec 64)) : Bool := (kept ex).all fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)

/-- A walk's environment. -/
abbrev cenv (m0 : MachineData) (Ws Rs : List Blk) (m : MachineData) (ret : BitVec 64) : Env :=
  wenv fsz m0 Ws Rs m ret

/-- What a leaf of a walk gives: the state, RSP at `d`. -/
structure CrLeaf [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (σ : RtState) (L : List Blk) (ex : List (Nat × BitVec 64)) (env : Env) (k : Nat) (lf : Leaf)
    (st : MachineState) : Prop where
  cr : ∀ d : Nat, lf.S.reg .rsp = some (.ptr 0 (d : Int)) → Cr rt S σ0 tb R m0 d σ L ex st.data
  hm : Match env lf.S st.data
  hc : CondsOk env lf.conds
  pc : lf.stop.Ok env k st
  off : ∀ p, ¬ scratchRet m0 S p → (∀ j w, env.regions[j + 1]? = some w → j + 1 ∉ env.roRegions →
    ¬ InRange w.1 w.2 p) → st.data.dmem.get? p = env.mem0.get? p

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
  {m0 m m1 m2 : MachineData} {ex ex' : List (Nat × BitVec 64)}

/-! ## The entry's facts -/

theorem Ent.pre (he : Ent rt S σ0 tb m0) : RtPre rt S σ0 m0 := he.call.1

theorem Ent.stk (he : Ent rt S σ0 tb m0) : StackOk m0 S := he.call.1.1

theorem Ent.random (he : Ent rt S σ0 tb m0) : RandomInit S σ0 m0 := he.keys.2.2.2.2.2.1

theorem Ent.std (he : Ent rt S σ0 tb m0) :
    StdReady S σ0 tb (fun p ↦ InRange (hashKeysCell tb) keysBytes p ∨ ∃ r ∈ hrkRegions, InRange r.1 r.2 p) m0 := he.keys.2.2.2.2.2.2.1

theorem Ent.img (he : Ent rt S σ0 tb m0) : TopoImage S σ0 tb m0 := he.keys.2.2.2.2.2.2.2

omit [Kraken.Labels] in
theorem no_blk (p : BitVec 64) : InBlks [] p → ¬ scratchRet m0 S p := fun h ↦ absurd h not_inBlks_nil

theorem statx_std : (addrOf statxStateLabel, 1) ∈ stdStatics tb := by simp [stdStatics]

theorem osf_mem : ((Kraken.label! hrkOsFunctions).toBitVec, 8) ∈ hrkWrites := by simp [hrkWrites]

/-- **The bytes the function writes** are its own to write. -/
theorem Ent.wr (he : Ent rt S σ0 tb m0) : WrOk σ0 [] m0 (WrC S tb m0) := by
  have hk := he.keys
  have hz : ∀ p, (m0.dmem.get? p).isSome → ¬ σ0.own p → (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 [] m0 p :=
    fun p h1 h2 ↦ ⟨h1, fun h ↦ h.elim h2 fun h ↦ h.elim (not_isNone_of_isSome h1) not_inBlks_nil⟩
  have hw : ∀ r ∈ hrkWrites, ∀ p, InRange r.1 r.2 p → (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 [] m0 p := fun r hr p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    have h := hk.2.2.2.2.1 r hr
    exact hz _ (h.1 i hi) (h.2.2 i hi).2
  have hkey : ∀ p, InRange (hashKeysCell tb) keysBytes p → (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 [] m0 p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact hz _ (hk.1 i hi) (hk.2.2.2.1 _ hp).2.1
  have hosf : ((Kraken.label! hrkOsFunctions).toBitVec, 8) ∈ hrkWrites := by simp [hrkWrites]
  have hgw : ∀ w ∈ hrkWrites, GotApart w.1 w.2 := he.random.2.2.2.2.2.2.2.2.1
  have hk8 : ∀ p, InRange (hashKeysCell tb) 8 p → InRange (hashKeysCell tb) keysBytes p := fun p hp ↦
    Nat.lt_of_lt_of_le hp (by decide)
  have hst := he.std.1 _ statx_std
  refine ⟨fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_⟩
  · rcases hp with hp | hp | hp | hp | ⟨-, hp | ⟨r, hr, hp⟩⟩
    · have hs : scratchRet m0 S p := by
        rw [scratch_iff he.stk.1] at hp
        rw [scratchRet_iff he.stk.1 he.stk.2.1]
        omega
      exact ⟨stackOk_mapped he.stk hs, zone_off_stack he.pre no_blk hs⟩
    · exact hw _ hosf p hp
    · exact hkey p (hk8 p hp)
    · obtain ⟨i, hi, rfl⟩ := inRange_off hp
      exact hz _ (hst.1 i hi) (he.std.2.2 _ ⟨_, statx_std, hp⟩).2.1
    · exact hkey p hp
    · exact hw r hr p hp
  · rcases hp with hp | hp | hp | hp | ⟨-, hp | ⟨r, hr, hp⟩⟩
    · refine he.pre.2.2.2.2.2 l hl i hi ?_
      rw [scratch_iff he.stk.1] at hp
      rw [scratchRet_iff he.stk.1 he.stk.2.1]
      omega
    · exact hgw _ hosf l hl i hi hp
    · exact hk.2.2.1 l hl i hi (hk8 _ hp)
    · exact hst.2.2 l hl i hi hp
    · exact hk.2.2.1 l hl i hi hp
    · exact hgw r hr l hl i hi hp

omit [Kraken.Labels] in
/-- One more kept word that the writes miss. -/
theorem missOk_add {o : Nat} {x : BitVec 64} {ex : List (Nat × BitVec 64)} {lim : List (Nat × Nat × Nat)}
    (h : missOk (kept ex) lim = true) (ho : missOk [o] lim = true) : missOk (kept ((o, x) :: ex)) lim = true := by
  have h1 : missOk (kept ((o, x) :: ex)) lim = (missOk [o] lim && missOk (kept ex) lim) := by
    simp only [missOk, kept, List.map_cons, List.cons_append, List.all_cons, List.all_nil, Bool.and_true]
  rw [h1, ho, h]
  rfl

/-- **The statics of `hashmap_random_keys`** are off the stack, and not the runtime's or in a block of the
function's. -/
theorem Ent.stat_still (he : Ent rt S σ0 tb m0) {p : BitVec 64} (hp : Stat p) :
    ¬ Zone σ0 [] m0 p ∧ ¬ scratchRet m0 S p := by
  obtain ⟨r, hr, hp⟩ := hp
  have h := he.keys.2.2.2.2.1 r (List.mem_append_left _ hr)
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  exact ⟨fun h' ↦ h'.elim (h.2.2 i hi).2 fun h' ↦ h'.elim (not_isNone_of_isSome (h.1 i hi)) not_inBlks_nil,
    (h.2.2 i hi).1⟩

omit [Kraken.Labels] in
/-- The `i`th byte of a short range is in it. -/
theorem inRange_small {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 8) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, nlit (by omega)]
  exact hi

/-- **The statics stay valid** if their bytes stay. -/
theorem random_of_same {d d' : DataMem} (h : ∀ p, Stat p → d'.get? p = d.get? p) (hr : RandomStatics d) :
    RandomStatics d' := by
  have h1 : ∀ i < 1, Stat ((Kraken.label! hrkAvail).toBitVec + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, inRange_small (n := 1) hi (by decide)⟩
  have h2 : ∀ i < 1, Stat ((Kraken.label! hrkInsecure).toBitVec + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), inRange_small (n := 1) hi (by decide)⟩
  have h3 : ∀ i < 4, Stat ((Kraken.label! hrkDevice).toBitVec + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨_, List.mem_cons_self, inRange_small (n := 8) (by omega) (by decide)⟩
  obtain ⟨⟨a, ha, ha'⟩, ⟨c, hc, hc'⟩, hd⟩ := hr
  exact ⟨⟨a, ha, ha'.of_agree fun i hi ↦ h _ (h1 i hi)⟩, ⟨c, hc, hc'.of_agree fun i hi ↦ h _ (h2 i hi)⟩,
    hd.imp (fun hw ↦ hw.of_agree fun i hi ↦ h _ (h3 i hi)) fun hw ↦ hw.of_agree fun i hi ↦ h _ (h3 i hi)⟩

/-- The function's stack is its own to write, and none of the statics. -/
theorem Ent.scr_ok (he : Ent rt S σ0 tb m0) {p : BitVec 64} (hp : scratch m0 S p) : WrC S tb m0 p ∧ ¬ Stat p :=
  ⟨.inl hp, fun h ↦ (he.stat_still h).2 (by
    rw [scratch_iff he.stk.1] at hp
    rw [scratchRet_iff he.stk.1 he.stk.2.1]
    omega)⟩

/-- `OS_FUNCTIONS` is the function's to write, and apart from the statics. -/
theorem Ent.osf_ok (he : Ent rt S σ0 tb m0) {p : BitVec 64} (hp : InRange (Kraken.label! hrkOsFunctions).toBitVec 8 p) :
    WrC S tb m0 p ∧ ¬ Stat p := by
  refine ⟨.inr (.inl hp), fun ⟨r, hr, hq⟩ ↦ ?_⟩
  have h1 : Apart r.1 r.2 (Kraken.label! hrkOsFunctions).toBitVec 8 :=
    (List.pairwise_append.mp he.random.2.2.2.2.1).2.2 r hr _ (List.mem_singleton_self _)
  have h2 := (he.random.2.2.2.2.2.2.1 r (List.mem_append_left _ (List.mem_append_left _ hr))).1
  have h3 := (he.random.2.2.2.2.2.2.1 _ (List.mem_append_left _ osf_mem)).1
  have h4 := (Sym.inRange_iff h2).mp hq
  have h5 : (Kraken.label! hrkOsFunctions).toBitVec.toNat ≤ p.toNat ∧
      p.toNat < (Kraken.label! hrkOsFunctions).toBitVec.toNat + 8 := (Sym.inRange_iff h3).mp hp
  unfold Apart at h1
  omega

/-- **A region of the image** is off the stack, and no byte of it is the runtime's or written. -/
theorem Ent.img_still (he : Ent rt S σ0 tb m0) {r : Blk} (hr : r ∈ topoImageReads) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ Zone σ0 [] m0 p ∧ ¬ WrC S tb m0 p := by
  obtain ⟨h1, h2, h3⟩ := he.img.1 r hr
  obtain ⟨h4, h5, -, hs⟩ := h3 p hp
  have h6 : ¬ InRange (hashKeysCell tb) keysBytes p := fun h ↦ hs ⟨_, mem_keys, h⟩
  have h7 : ¬ StdStatic tb p := fun ⟨w, hw, h⟩ ↦ hs ⟨w, mem_std hw, h⟩
  have h8 : ∀ w ∈ hrkWrites, ¬ InRange w.1 w.2 p := fun w hw h ↦ hs ⟨w, mem_hrk hw, h⟩
  obtain ⟨i, hi, hpi⟩ := inRange_off hp
  have h9 : (m0.dmem.get? p).isSome := hpi ▸ h1 i hi
  refine ⟨fun h ↦ h.elim h5 fun h ↦ h.elim (not_isNone_of_isSome h9) not_inBlks_nil, fun h ↦ ?_⟩
  rcases h with hq | hq | hq | hq | ⟨-, hq | ⟨w, hw, hq⟩⟩
  · refine h4 ?_
    rw [scratch_iff he.stk.1] at hq
    rw [scratchRet_iff he.stk.1 he.stk.2.1]
    omega
  · exact h8 _ osf_mem hq
  · exact h6 (Nat.lt_of_lt_of_le hq (by decide))
  · exact h7 ⟨_, statx_std, hq⟩
  · exact h6 hq
  · exact h8 w hw hq

/-- A region of the image, as a walk's range. -/
theorem Ent.img_win (he : Ent rt S σ0 tb m0) (hk : KeptOff (Zone σ0 [] m0) m0.dmem m.dmem) {r : Blk} (hr : r ∈ topoImageReads)
    (h0 : 0 < r.2) : Win S m0 m r := by
  obtain ⟨h1, h2, h3⟩ := he.img.1 r hr
  exact ⟨h0, fun i hi ↦ hk _ (he.img_still hr (inRange_at h2 hi)).1 (h1 i hi), h2, fun i hi ↦ (h3 _ (inRange_at h2 hi)).1⟩

/-- **A word of the image** is there throughout. -/
theorem Ent.img_word (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrC S tb m0) R m0 σ L m) {r : Blk}
    (hr : r ∈ topoImageReads) {o n v : Nat} (ho : o + n ≤ r.2)
    (hw : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v := by
  have hin : ∀ i < n, InRange r.1 r.2 (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add]
    exact inRange_at (he.img.1 r hr).2.1 (by omega)
  exact hB.word hw (fun i hi ↦ (he.img_still hr (hin i hi)).1) fun i hi ↦ (he.img_still hr (hin i hi)).2

/-- The GOT slot of one of `topoLibcSyms` is a region of the image. -/
theorem slot_img {l : Label} (hl : l ∈ topoLibcSyms) : (gotAddr l, 8) ∈ topoImageReads :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_append_left _ hl, rfl⟩))

/-- A constant that `perf_cores` reads is a region of the image. -/
theorem own_img {l : Label} {n : Nat} (hl : (l, n) ∈ topoImageOwn) :
    ((Kraken.label! l).toBitVec, n) ∈ topoImageReads :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(l, n), List.mem_append_left _ hl, rfl⟩)

/-- A constant that `perf_cores` reads, as a loop's module needs it. -/
theorem Ent.own_rd (he : Ent rt S σ0 tb m0) (hk : KeptOff (Zone σ0 [] m0) m0.dmem m.dmem) {l : Label} {n : Nat}
    (hl : (l, n) ∈ topoImageOwn) :
    Rd m.dmem (Kraken.label! l).toBitVec n :=
  let h := he.img.1 _ (own_img hl)
  ⟨fun i hi ↦ hk _ (he.img_still (own_img hl) (inRange_at h.2.1 hi)).1 (h.1 i hi), h.2.1⟩

/-- A slot of `topoLibcSyms` holds its function's address. -/
theorem Ent.libc_known (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrC S tb m0) R m0 σ L m) {l : Label}
    (hl : l ∈ topoLibcSyms) :
    ∀ i < 8, m.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) = some (byteOf (Kraken.label! l).toBitVec i) := by
  refine WordAt.bytes (he.img_word hB (slot_img hl) (o := 0) (n := 8) (Nat.le_refl 8) ?_)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact he.img.2.1 l hl

/-- **A region that `hashmap_random_keys` reads**: off the stack, not the runtime's, not written. -/
theorem Ent.hrk_still (he : Ent rt S σ0 tb m0) {r : Blk} (hr : r ∈ hrkReads) (hm : Mapped m0.dmem r.1 r.2)
    {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ Zone σ0 [] m0 p ∧ ¬ WrC S tb m0 p := by
  have hrr : r ∈ hrkRegions := List.mem_append_right _ hr
  obtain ⟨i, hi, hpi⟩ := inRange_off hp
  obtain ⟨-, h2⟩ := he.random.2.2.2.2.2.2.1 r hrr
  have h9 : (m0.dmem.get? p).isSome := hpi ▸ hm i hi
  have hwr : ∀ w ∈ hrkWrites, ¬ InRange w.1 w.2 p := fun w hw hq ↦ by
    have ha := he.random.2.2.2.2.2.1 w hw r hr
    have h3 := (Sym.inRange_iff (he.random.2.2.2.2.2.2.1 w (List.mem_append_left _ hw)).1).mp hq
    have h4 := (Sym.inRange_iff (he.random.2.2.2.2.2.2.1 r hrr).1).mp hp
    unfold Apart at ha
    omega
  refine ⟨fun h ↦ h.elim (hpi ▸ (h2 i hi).2) fun h ↦ h.elim (not_isNone_of_isSome h9) not_inBlks_nil, fun h ↦ ?_⟩
  have hkey : ¬ InRange (hashKeysCell tb) keysBytes p := fun hq ↦ (he.keys.2.2.2.1 p hq).2.2.2 r hrr hp
  rcases h with hq | hq | hq | hq | ⟨-, hq | ⟨w, hw, hq⟩⟩
  · refine (hpi ▸ (h2 i hi).1 : ¬ scratchRet m0 S p) ?_
    rw [scratch_iff he.stk.1] at hq
    rw [scratchRet_iff he.stk.1 he.stk.2.1]
    omega
  · exact hwr _ osf_mem hq
  · exact hkey (Nat.lt_of_lt_of_le hq (by decide))
  · exact (he.std.2.2 p ⟨_, statx_std, hq⟩).2.2 (.inr ⟨r, hrr, hp⟩)
  · exact hkey hq
  · exact hwr w hw hq

/-- The slot of `__errno_location`. -/
theorem Ent.errno_slot (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrC S tb m0) R m0 σ L m) :
    Win S m0 m (gotAddr "__errno_location", 8) ∧
      WordAt m.dmem (gotAddr "__errno_location") 8 (Kraken.label! "__errno_location").toBitVec.toNat := by
  have hr : (gotAddr "__errno_location", 8) ∈ hrkReads := by simp [hrkReads, hrkLibcSyms]
  have hw : WordAt m0.dmem (gotAddr "__errno_location") 8 (Kraken.label! "__errno_location").toBitVec.toNat :=
    he.random.2.2.2.1.1 "__errno_location" (by simp [hrkLibcSyms])
  obtain ⟨h1, h2⟩ := he.random.2.2.2.2.2.2.1 _ (List.mem_append_right _ hr)
  have hin : ∀ i < 8, InRange (gotAddr "__errno_location") 8 (gotAddr "__errno_location" + BitVec.ofNat 64 i) :=
    fun i hi ↦ inRange_at h1 hi
  exact ⟨⟨Nat.succ_pos 7, fun i hi ↦ hB.kept _ (he.hrk_still hr hw.1 (hin i hi)).1 (hw.1 i hi), h1, fun i hi ↦ (h2 i hi).1⟩,
    hB.word hw (fun i hi ↦ (he.hrk_still hr hw.1 (hin i hi)).1) fun i hi ↦ (he.hrk_still hr hw.1 (hin i hi)).2⟩

/-- `OS_FUNCTIONS`, which the code writes. -/
theorem Ent.osf_win (he : Ent rt S σ0 tb m0) (hk : KeptOff (Zone σ0 [] m0) m0.dmem m.dmem) :
    Win S m0 m ((Kraken.label! hrkOsFunctions).toBitVec, 8) := by
  obtain ⟨h1, h2, h3⟩ := he.keys.2.2.2.2.1 _ osf_mem
  exact ⟨Nat.succ_pos 7, fun i hi ↦ hk _ (zone_nil (h1 i hi) (h3 i hi).2) (h1 i hi), h2, fun i hi ↦ (h3 i hi).1⟩

/-! ## A walk -/

/-- A walk's writes keep the words it misses. -/
theorem _root_.ProverAsm.Runtime.Topo.HashSet.Fr.miss {F d d' : Nat} {cs : List Reg64} {Ws Rs : List Blk}
    {ret : BitVec 64} {S1 : SState}
    {lim : List (Nat × Nat × Nat)} (hF' : F = fsz) (h : Fr F d ex pu cs m0 m) (h0 : StackOk m0 S) (hF : F ≤ S)
    (hW : ∀ w ∈ Ws, Win S m0 m w) (hm : Match (wenv F m0 Ws Rs m ret) S1 m1)
    (hs : SameOutside m.dmem m1.dmem (InLim (wenv F m0 Ws Rs m ret) lim))
    (hl : limOk F (Ws.map (·.2)) lim = true) (hms : missOk (kept ex) lim = true)
    (h1 : S1.reg .rsp = some (.ptr 0 (d' : Int))) (hcs : keepsAll cs S1 = true) : Fr F d' ex pu cs m0 m1 := by
  subst hF'
  refine ⟨(hm.regs .rsp _ h1).trans (eval_ptr (sz := fsz + 8) rfl d'), fun q hq ↦ ?_, fun r hr ↦ ?_,
    hm.df.trans h.df⟩
  · have hq1 : q.1 ∈ kept ex := by
      simp only [svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
      simp only [kept, List.mem_append, List.mem_map, List.mem_singleton]
      rcases hq with hq | ⟨x, hx, rfl⟩ | rfl
      · exact .inl (.inl ⟨q, hq, rfl⟩)
      · exact .inl (.inr ⟨x, hx, rfl⟩)
      · exact .inr rfl
    have h2 := List.all_eq_true.mp hms _ hq1
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
    obtain ⟨h2, h3⟩ := h2
    refine (h.saved q hq).of_agree fun i hi ↦ hs _ fun ⟨w, hw, b, sz, hb, h4, h5⟩ ↦ ?_
    rw [addr_add] at h4 h5
    have h6 := h3 w hw
    have h7 := List.all_eq_true.mp hl w hw
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
      List.length_map] at h6 h7
    by_cases hz : w.1 = 0
    · rw [hz] at hb
      have hb' : some (HashSet.fr fsz m0, fsz + 8) = some (b, sz) := hb
      cases hb'
      rw [fr_off h0 hF (o := q.1 + i) (by omega)] at h4 h5
      rw [fr_toNat h0 hF] at h4 h5
      omega
    · rcases h7 with h7 | ⟨⟨h8, h9⟩, h7⟩
      · exact hz h7.1
      obtain ⟨n, hn⟩ : ∃ n, w.1 = n + 1 := ⟨w.1 - 1, by omega⟩
      rw [hn] at hb h7
      have hb' : (Ws ++ Rs)[n]? = some (b, sz) := hb
      rw [List.getElem?_append_left (by omega)] at hb'
      rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map, hb', Option.map_some,
        Option.getD_some] at h7
      simp only at h7
      have hin : b.toNat ≤ (HashSet.fr fsz m0 + BitVec.ofNat 64 (q.1 + i)).toNat ∧
          (HashSet.fr fsz m0 + BitVec.ofNat 64 (q.1 + i)).toNat < b.toNat + sz := ⟨by omega, by omega⟩
      exact win_off (hW _ (List.mem_of_getElem? hb')) (frame_scr h0 hF (i := q.1 + i) (by omega)) hin
  · exact (hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp hcs r hr))).trans (h.cs r hr)

end

section
variable [Host] {rt : Runtime} {S k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
  {m0 : MachineData} {ex ex' : List (Nat × BitVec 64)} {st : MachineState}

/-- **A walk** of `perf_cores` from a state of its body: `Ws` the ranges it writes (`hin`: the function's), `Rs` the
ranges it only reads, `lim` its writes, which miss the words `ex'` that are kept. -/
theorem Cr.step {cuts : List Nat} {i j : Nat} {sizes ro : List Nat} {regs : List (Reg64 × Sym)}
    {labs : List (Label × Nat)} {kn : List Write} {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)}
    {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst sizes ro regs labs kn al bd) = some lv) (he : Ent rt S σ0 tb m0)
    (hS : fsz ≤ S) (hC : Cr rt S σ0 tb R m0 8 σ L ex st.data) (Ws Rs : List Blk) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true) (hro : ro = List.range' (Ws.length + 1) Rs.length)
    (hsz : RegionsOk sizes ((HashSet.fr fsz m0, fsz + 8) :: (Ws ++ Rs))) (hwin : ∀ r ∈ Ws ++ Rs, Win S m0 st.data r)
    (hpw : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hap : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2)
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((cenv m0 Ws Rs st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) =
      (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hb : AllOf (fun p ↦ (p.1.eval (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz (Ws.map (·.2)) lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') lim = true)
    (hin : ∀ w ∈ Ws, ∀ p, InRange w.1 w.2 p → (WrC S tb m0 p ∧ ¬ Stat p) ∨ InBlks L p) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st',
      CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st := by
  have hWw : ∀ w ∈ Ws, Win S m0 st.data w := fun w hw ↦ hwin w (List.mem_append_left _ hw)
  refine wstep (j := j) hp hw (wenv_wf he.stk hS (hC.body.stack he.pre no_blk) hwin hpw hap) hpc hj hro hsz hr hl hk ha hb lim hlim
    fun lf hlf st' h hk' hs ↦ mem_of_allOf cont hlf st' ?_
  obtain ⟨hm, hc, hpc'⟩ := h
  have hsp := he.stk.1
  refine ⟨fun d hd ↦ ⟨hC.body.leaf he.wr he.stk hS hWw hk' hs hlo (Nat.le_refl _) (fun _ h ↦ .inl h) fun w hw p hp ↦
      (hin w hw p hp).imp And.left id, (hC.fr.sub hsub).miss rfl he.stk hS hWw hm hs hlo hms hd rfl,
    fun h0 ↦ random_of_same (fun p hp ↦ hs p fun hq ↦ ?_) (hC.rnd h0)⟩, hm, hc, hpc',
    fun p hp hw ↦ hs p fun hq ↦ ?_⟩
  · have h1 := he.stat_still hp
    rcases inLim hlo hq with hq | ⟨w, hw, hq⟩
    · refine h1.2 ((scratchRet_iff he.stk.1 he.stk.2.1).mpr ?_)
      rw [fr_toNat he.stk hS] at hq
      omega
    · exact (hin w hw p ((Sym.inRange_iff (hWw w hw).2.2.1).mpr hq)).elim (fun h ↦ h.2 hp)
        fun h ↦ h1.1 (hC.body.zone p h)
  · rcases inLim hlo hq with hq | ⟨w, hw', hq⟩
    · refine hp ((scratchRet_iff he.stk.1 he.stk.2.1).mpr ?_)
      rw [fr_toNat he.stk hS] at hq
      omega
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hw'
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      refine hw i w ?_ ?_ ((Sym.inRange_iff (hWw w hw').2.2.1).mpr hq)
      · show (Ws ++ Rs)[i]? = _
        rw [List.getElem?_append_left hlt]
        exact hi
      · show i + 1 ∉ List.range' (Ws.length + 1) Rs.length
        rw [List.mem_range'_1]
        omega

/-- **A walk that reads and writes its frame only.** -/
theorem Cr.step0 {cuts : List Nat} {i j : Nat} {regs : List (Reg64 × Sym)} {bd : List (Sym × Nat)}
    {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst [840] [] regs [] [] [] bd) = some lv) (he : Ent rt S σ0 tb m0)
    (hS : fsz ≤ S) (hC : Cr rt S σ0 tb R m0 8 σ L ex st.data) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true)
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (cenv m0 [] [] st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hb : AllOf (fun p ↦ (p.1.eval (cenv m0 [] [] st.data (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz [] lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') lim = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st',
      CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 [] [] st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  Cr.step hp hw he hS hC [] [] hpc hj rfl ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) .nil (fun _ h ↦ nomatch h) hr trivial
    (fun _ h ↦ nomatch h) trivial hb lim hlim hlo hsub hms (fun _ h ↦ nomatch h) cont

end

/-! ## A call -/

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {R L L' tk gv : List Blk}
  {m0 m m1 m2 : MachineData} {ex ex' : List (Nat × BitVec 64)} {G : BitVec 64 → Prop}

/-- The state with other registers and flags. -/
theorem Cr.regs {d : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m) (hm : m1.dmem = m.dmem) (hd : m1.df = m.df)
    (hr : reg m1 .rsp = reg m .rsp) : Cr rt S σ0 tb R m0 d σ L ex m1 :=
  ⟨h.body.congr hm, ⟨hr.trans h.fr.rsp, fun q hq ↦ by rw [hm]; exact h.fr.saved q hq, fun _ h ↦ (nomatch h),
    hd.trans h.fr.df⟩, fun h0 ↦ by rw [hm]; exact h.rnd h0⟩

/-- The state with other words of the frame. -/
theorem Cr.withFr {d : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m) (hf : Fr fsz d ex' pu [] m0 m) :
    Cr rt S σ0 tb R m0 d σ L ex' m := ⟨h.body, hf, h.rnd⟩

/-- **A stretch that only reads** keeps the state. -/
theorem Cr.kp {d : Nat} {cl : List Reg64} (h : Cr rt S σ0 tb R m0 d σ L ex m) (hk : Kp cl m m1)
    (hr : cl.contains .rsp = false) : Cr rt S σ0 tb R m0 d σ L ex m1 := h.regs hk.mem hk.df (hk.regs .rsp hr)

/-- The bytes of one of the function's blocks. -/
theorem Cr.blkRd {d : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m) {p : BitVec 64} {n : Nat} (hb : (p, n) ∈ L) :
    Rd m.dmem p n :=
  let hl := h.body.at_.2.1.2.2 _ (h.body.mem_live hb)
  ⟨hl.1, hl.2.1⟩

/-- The size of one of the function's blocks fits in a register. -/
theorem Cr.blk_lt {d : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m) {p : BitVec 64} {n : Nat} (hb : (p, n) ∈ L) :
    n < 2 ^ 64 := by
  have hl := h.body.at_.2.1.2.2 _ (h.body.mem_live hb)
  have h1 : p.toNat + n ≤ 2 ^ 64 := hl.2.1
  have h2 : p.toNat ≠ 0 := fun h0 ↦ hl.2.2.1 (BitVec.eq_of_toNat_eq h0)
  omega

/-- A part of one of the function's blocks, as a walk's range. -/
theorem Cr.blkWin {d : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m) (he : Ent rt S σ0 tb m0) {p : BitVec 64} {n o k : Nat}
    (hb : (p, n) ∈ L) (hk : 0 < k) (ho : o + k ≤ n) (h64 : o < 2 ^ 64) : Win S m0 m (p + BitVec.ofNat 64 o, k) := by
  have h1 := h.blkRd hb
  have h2 := h1.sub ho h64
  refine ⟨hk, h2.1, h2.2, fun i hi hs ↦ ?_⟩
  have hi : i < k := hi
  rw [addr_add] at hs
  exact zone_off_stack he.pre no_blk hs (h.body.zone _ ⟨_, hb, inRange_at h1.2 (show o + i < n by omega)⟩)

/-- **A walk that writes its frame only** leaves the function's blocks as they are. -/
theorem CrLeaf.keeps [Host] {k : Nat} {Rs : List Blk} {ret : BitVec 64} {lf : Leaf} {st : MachineState} {d : Nat}
    (h : CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 [] Rs m ret) k lf st) (he : Ent rt S σ0 tb m0)
    (hC : Cr rt S σ0 tb R m0 d σ L ex m) {a : BitVec 64} {n : Nat} (hb : (a, n) ∈ L) :
    ∀ o < n, st.data.dmem.get? (a + BitVec.ofNat 64 o) = m.dmem.get? (a + BitVec.ofNat 64 o) := fun o ho ↦
  h.off _ (fun hs ↦ zone_off_stack he.pre no_blk hs (hC.body.zone _ ⟨_, hb, inRange_at (hC.blkRd hb).2 ho⟩))
    fun j w hw hn ↦ absurd (by
      show j + 1 ∈ List.range' 1 Rs.length
      have h1 : j + 1 < ((HashSet.fr fsz m0, fsz + 8) :: Rs).length := (List.getElem?_eq_some_iff.mp hw).1
      rw [List.length_cons] at h1
      rw [List.mem_range'_1]
      omega) hn

/-- The bytes of the frame. -/
theorem Cr.frameRd {d : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {o n : Nat}
    (ho : o + n ≤ fsz + 8) : Rd m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) n := by
  have h0 : Rd m.dmem (HashSet.fr fsz m0) (fsz + 8) :=
    ⟨fun i hi ↦ h.body.stack he.pre no_blk _ (frame_scr he.stk hS hi), fr_noWrap he.stk hS⟩
  have hfz : fsz = 832 := rfl
  exact h0.sub ho (by omega)

/-- **A stretch that writes one of the function's blocks** keeps the state. -/
theorem Cr.wr {cl : List Reg64} {d : Nat} {p : BitVec 64} {n : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m)
    (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hk : Wr cl (InRange p n) m m1) (hb : (p, n) ∈ L)
    (hr : cl.contains .rsp = false) (hks : (kept ex).all (fun o ↦ decide (o ≤ fsz)) = true) :
    Cr rt S σ0 tb R m0 d σ L ex m1 := by
  refine ⟨h.body.write he.wr hk.kept hk.same fun q hq ↦ .inr ⟨_, hb, hq⟩, ⟨(hk.regs .rsp hr).trans h.fr.rsp,
    fun q hq ↦ ?_, fun _ h ↦ (nomatch h), hk.df.trans h.fr.df⟩, fun h0 ↦ random_of_same (fun p' hp ↦ hk.same p' fun hq ↦
      (he.stat_still hp).1 (h.body.zone p' ⟨_, hb, hq⟩)) (h.rnd h0)⟩
  have hq1 : q.1 ∈ kept ex := by
    simp only [svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
    simp only [kept, List.mem_append, List.mem_map, List.mem_singleton]
    rcases hq with hq | ⟨x, hx, rfl⟩ | rfl
    · exact .inl (.inl ⟨q, hq, rfl⟩)
    · exact .inl (.inr ⟨x, hx, rfl⟩)
    · exact .inr rfl
  have h2 := of_decide_eq_true (List.all_eq_true.mp hks _ hq1)
  refine (h.fr.saved q hq).of_agree fun i hi ↦ hk.same _ fun hp ↦ ?_
  rw [addr_add] at hp
  exact zone_off_stack he.pre no_blk (frame_scr he.stk hS (by omega)) (h.body.zone _ ⟨_, hb, hp⟩)

omit [Kraken.Labels] in
/-- Two pieces of the frame with no byte in common. -/
theorem frame_miss (h0 : StackOk m0 S) (hF : fsz ≤ S) {a n o : Nat} (hn : 0 < n) (ha : a + n ≤ fsz + 8)
    (ho : o < fsz + 8) (h : o < a ∨ a + n ≤ o) :
    ¬ InRange (HashSet.fr fsz m0 + BitVec.ofNat 64 a) n (HashSet.fr fsz m0 + BitVec.ofNat 64 o) := by
  have h1 := fr_off h0 hF ho
  have h2 := fr_off h0 hF (o := a) (by omega)
  have h3 := h0.1
  have h4 := h0.2.1
  rw [Sym.inRange_iff (by rw [h2]; omega), h1, h2]
  omega

/-- Any word of the frame has a value. -/
theorem Cr.anyWord {d : Nat} (h : Cr rt S σ0 tb R m0 d σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {o : Nat}
    (ho : o + 8 ≤ fsz + 8) : ∃ f : BitVec 64, WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 f.toNat := by
  have h1 := wordAt_self (h.frameRd he hS ho).1
  refine ⟨BitVec.ofNat 64 (wordOf m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8), ?_⟩
  rw [nlit (Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide))]
  exact h1

theorem Cr.rsp0 (h : Cr rt S σ0 tb R m0 0 σ L ex m) : rspOf m = HashSet.fr fsz m0 := h.fr.rsp0

/-- **A callee's entry.** -/
theorem Cr.callPre (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) :
    CallPre rt S' σ m := by
  refine ⟨h.body.rtPre he.pre no_blk h.rsp0 hS, h.fr.df, ?_⟩
  have h1 := he.stk.1
  have h2 := he.call.2.2
  have hfz : fsz = 832 := rfl
  rw [h.rsp0, fr_toNat he.stk (by omega)]
  omega

/-- A callee's entry, with the blocks it takes. -/
theorem Cr.callOk (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hL : L.Perm (tk ++ L')) : CallOk rt S' σ tk m :=
  h.body.callOk ⟨he.call, ⟨_, List.Perm.refl _⟩, no_blk⟩ h.rsp0 hS (by decide) h.fr.df hL

/-- **Bytes of the frame** handed to a callee. -/
theorem Cr.outOk (h : Cr rt S σ0 tb R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {o n : Nat}
    (h8 : 8 ≤ o) (hn : o + n ≤ fsz + 8) : OutOk σ S' m (HashSet.fr fsz m0 + BitVec.ofNat 64 o) n := by
  have h1 := he.stk.1
  have h2 := he.stk.2.1
  have hF : fsz ≤ S := by omega
  have h3 := fr_toNat he.stk hF
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · refine ⟨⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), Nat.le_of_lt (BitVec.isLt _),
      fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩, fun _ _ _ _ hq ↦ Nat.not_lt_zero _ hq⟩
  have h4 : (HashSet.fr fsz m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - fsz + o := fr_off he.stk hF (by omega)
  refine ⟨h.body.frame he.pre no_blk h.rsp0 hS (by omega) (by omega), fun l hl i hi hq ↦ ?_⟩
  obtain ⟨j, hj, hq⟩ := inRange_off hq
  rw [addr_add] at hq
  refine he.pre.2.2.2.2.2 l hl i hi ?_
  rw [hq]
  exact frame_scr he.stk hF (by omega)

/-- **A call's return**: the callee takes the blocks `tk` of `L`, gives `gv` and writes `G`, which misses the words
`ex'` that are kept. -/
theorem Cr.call (h : Cr rt S σ0 tb R m0 0 σ L ex m1) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p → (WrC S tb m0 p ∧ ¬ Stat p) ∨ InBlks L p) (hsub : ∀ q ∈ ex', q ∈ ex)
    (hks : (kept ex').all (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true)
    (hGf : ∀ o ∈ kept ex', ∀ i < 8, ¬ G (HashSet.fr fsz m0 + BitVec.ofNat 64 (o + i))) :
    Cr rt S σ0 tb R m0 8 σ' (gv ++ L') ex' m2 := by
  have hF : fsz ≤ S := by omega
  have htk : ∀ p, InBlks tk p → InBlks L p := fun p ⟨b, hb, hp⟩ ↦
    ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩
  have hscr : ∀ p, scratch m1 S' p → scratch m0 S p := fun p h' ↦ by
    have h1 := he.stk.1
    rw [scratch_iff (by rw [h.rsp0, fr_toNat he.stk hF]; omega), h.rsp0, fr_toNat he.stk hF] at h'
    rw [scratch_iff h1]
    omega
  refine ⟨h.body.call e hL fun p hp ↦ hp.elim (fun h' ↦ (hG p h').imp And.left id) fun h' ↦ .inl (.inl (hscr p h')),
    ⟨?_, fun q hq ↦ ?_, fun r hr ↦ (nomatch hr), e.df⟩,
    fun h0 ↦ random_of_same (fun p hp ↦ e.post.2.2.2.1 p fun hq ↦ ?_) (h.rnd h0)⟩
  · rw [hr, h.rsp0]
  · have hq0 : q ∈ ex ++ svOf fsz m0 pu := by
      rw [List.mem_append] at hq ⊢
      exact hq.imp (hsub q) id
    have hq1 : q.1 ∈ kept ex' := by
      simp only [svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
      simp only [kept, List.mem_append, List.mem_map, List.mem_singleton]
      rcases hq with hq | ⟨x, hx, rfl⟩ | rfl
      · exact .inl (.inl ⟨q, hq, rfl⟩)
      · exact .inl (.inr ⟨x, hx, rfl⟩)
      · exact .inr rfl
    have h2 := List.all_eq_true.mp hks _ hq1
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
    refine (h.fr.saved q hq0).of_agree fun i hi ↦ e.post.2.2.2.1 _ ?_
    rw [addr_add]
    exact call_avoid h.body he.pre no_blk h.rsp0 hS htk (by omega) (by omega) (hGf _ hq1 i hi)
  · have h1 := (he.stat_still hp).1
    rcases hq with hq | hq | (hq | hq) | hq
    · exact h1 (h.body.own p hq)
    · exact (he.scr_ok (hscr p hq)).2 hp
    · exact (hG p hq).elim (fun h ↦ h.2 hp) fun h' ↦ h1 (h.body.zone p h')
    · exact h1 (h.body.zone p (htk p hq))
    · exact h1 ((isNone_of_keptOff h.body.kept hq).elim id fun h ↦ .inr (.inl h))

/-- **A block the function keeps stays as it is** through a call that does not write it. -/
theorem Cr.call_keeps (h : Cr rt S σ0 tb R m0 0 σ L ex m1) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hL : L.Perm (tk ++ L')) {b : Blk} (hb : b ∈ L') {p : BitVec 64}
    (hp : InRange b.1 b.2 p) (hG : ¬ G p) : m2.dmem.get? p = m1.dmem.get? p := by
  have hF : fsz ≤ S := by omega
  have hbL : b ∈ L := hL.mem_iff.mpr (List.mem_append_right _ hb)
  obtain ⟨g1, g2⟩ := h.body.blk_byte ⟨b, hbL, hp⟩
  have hz := h.body.zone p ⟨b, hbL, hp⟩
  refine e.post.2.2.2.1 p fun hq ↦ ?_
  rcases hq with hq | hq | (hq | ⟨a, ha, hq⟩) | hq
  · exact g2 hq
  · refine zone_off_stack he.pre no_blk ?_ hz
    have h1 := he.stk.1
    rw [scratch_iff (by rw [h.rsp0, fr_toNat he.stk hF]; omega), h.rsp0, fr_toNat he.stk hF] at hq
    rw [scratchRet_iff h1 he.stk.2.1]
    omega
  · exact hG hq
  · obtain ⟨K, hK⟩ := h.body.live
    have hd := h.body.at_.2.1.2.1
    unfold LiveDisjoint at hd
    replace hd := ((hK.trans (hL.append_right _)).pairwise_iff (R := fun x y : Blk ↦ Apart x.1 x.2 y.1 y.2)
      fun h ↦ Or.symm h).mp hd
    have ha' := (List.pairwise_append.mp (List.pairwise_append.mp hd).1).2.2 a ha b hb
    have h3 := (Sym.inRange_iff (h.body.at_.2.1.2.2 b (h.body.mem_live hbL)).2.1).mp hp
    have h4 := (Sym.inRange_iff (h.body.at_.2.1.2.2 a
      (h.body.mem_live (hL.mem_iff.mpr (List.mem_append_left _ ha)))).2.1).mp hq
    unfold Apart at ha'
    omega
  · exact not_isNone_of_isSome g1 hq

/-! ## The C library's calls -/

/-- A call that std does not repeat. -/
theorem _root_.ProverAsm.Runtime.Topo.OncePost.eff (h : OncePost rt S' σ G m m1) :
    ∃ σ', Eff rt S' σ σ' G [] [] m m1 := by
  obtain ⟨⟨σ', h1, h2, h3, h4⟩, h5⟩ := h
  exact ⟨σ', rtPost_mono h1 (fun _ h ↦ .inl h) fun _ h ↦ h.elim, fun p hp ↦ (h2 p hp).imp id .inl,
    fun R hR ↦ ⟨[], by rw [h3]; exact hR⟩, fun _ hb ↦ (nomatch hb), h4, h5, fun _ h ↦ .inl (h3 ▸ h)⟩

/-- A call that writes its stack only. -/
theorem eff_scratch (h : CallPre rt S' σ m) (hn : NoEffectPost S' m m1) (hd : m1.df = false) :
    Eff rt S' σ σ NoG [] [] m m1 := by
  have h1 := h.1.1.1
  have h2 := h.1.1.2.1
  have hs : ∀ p, scratch m S' p → scratchRet m S' p := fun p hp ↦ by
    rw [scratch_iff h1] at hp
    rw [scratchRet_iff h1 h2]
    omega
  have hW : WrOk σ [] m (scratch m S') := ⟨fun p hp ↦ ⟨stackOk_mapped h.1.1 (hs p hp),
    zone_off_stack h.1 (fun _ h ↦ absurd h not_inBlks_nil) (hs p hp)⟩,
    fun l hl i hi hp ↦ h.1.2.2.2.2.2 l hl i hi (hs _ hp)⟩
  have hl : σ.live.Perm ([] ++ σ.live) := List.Perm.refl _
  exact ((Body.start h.1 hl).write hW hn.2.2 hn.1 fun _ h ↦ .inl h).eff hl (.refl _) (fun _ h ↦ .inl h) hn.2.1 hd

end

section
variable [Host] {rt : Runtime} {S S' k j : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L L' : List Blk}
  {m0 : MachineData} {ex : List (Nat × BitVec 64)} {st : MachineState}

/-- A contract whose run may stop, from a state at its entry. -/
theorem stop_apply {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : TopoOrStop entry P Q) (hpc : st.pc = entry) (hP : P st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
      Q st.data st'.data) ∨ TopoStop st') st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  exact h m hP

/-- **`free`** of one of the function's blocks. The callee-saved registers are kept. -/
theorem Cr.free (h : Cr rt S σ0 tb R m0 0 σ L ex st.data) (hf : FreeSpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! "free" ∧ retOf st.data = Host.addrOf (k + j)) {p : BitVec 64}
    {n : Nat} (hdi : reg st.data .rdi = p) (hL : L.Perm ([(p, n)] ++ L')) (hks : keptOk ex = true) :
    Eventually (step1 Host.exe) (fun st' ↦ Back rt S k σ0 tb R m0 ex j L' st' ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      ∀ b ∈ L', ∀ q, InRange b.1 b.2 q → st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  have hm : (p, n) ∈ L := hL.mem_iff.mpr (List.mem_append_left _ (List.mem_singleton_self _))
  have hl := h.body.at_.2.1.2.2 _ (h.body.mem_live hm)
  refine (Spec.apply (hf σ n) hpc.1 ⟨⟨(h.callPre he hS).1, .inr ⟨by rw [hdi]; exact h.body.mem_live hm,
    by rw [hdi]; exact hl.1,
    by rw [hdi]; exact ⟨hl.2.1, fun i hi ↦ ((h.body.blk he.pre no_blk h.fr.rsp0 hS hm).2.2 i hi).2⟩⟩⟩, (by call_rule h.fr.df)⟩).mono fun st' ⟨h1, h2, h3, h4⟩ ↦ ?_
  obtain ⟨σ', e⟩ := Eff.of_free h3 (by rw [hdi]; exact hl.2.2.1) h4
  rw [hdi] at e
  exact ⟨⟨h1.trans hpc.2, σ', h.call he hS e h2 hL (fun _ h ↦ h.elim) (fun _ h ↦ h) hks fun _ _ _ _ h ↦ h⟩, e.post.1.1,
    fun b hb q hq ↦ h.call_keeps he hS e hL hb hq id⟩

end

end

end ProverAsm.Runtime.Topo.PerfCores
