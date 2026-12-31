module

public import ProverAsm.Runtime.X64.Topology.KeptOff
public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.Mount.Contract
public import ProverAsm.Runtime.X64.Topology.Mount.Scan
public import Bridge.ProverX64V3Clmul.Code.Runtime.FindMountpoint

/-!
# `find_mountpoint`: the state between two walks

`Fm rt S σ0 R m0 d σ L ex m`: the function, entered at `m0` with the runtime at `σ0`, is at `m` with the runtime at `σ`
and holds the live blocks `L`. RSP is `d` above the frame's base, RBP `648`, and the frame holds the words `ex`.

- `Ent`: the entry, and what it says of the image: `Ent.img_win`, `img_word`.
- `Fm.step`: a walk, by its leaves (`FmLeaf`). No walk writes a block of the function's or the runtime's memory
  (`FmLeaf.zone`).
- `Fm.ret`: a call's return (`Bk`).
- `MountInfo.with`'s two directions: `with_ok`, `with_eff`.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- The frame's bytes below the return address: the pushes, the locals and a call's return address. -/
abbrev fsz : Nat := 656

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := HashSet.fr fsz m0

/-- The pushed registers. -/
abbrev pu : List (Reg64 × Nat) := [(.rbx, 608), (.r12, 616), (.r13, 624), (.r14, 632), (.r15, 640), (.rbp, 648)]

/-- **The entry.** -/
structure Ent [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (m0 : MachineData) : Prop where
  io : IoOk rt S σ0 tb [] m0
  out : OutN σ0 S tb m0 (reg m0 .rdi) 40
  path : CallerBytes σ0 S m0 (reg m0 .rsi) (reg m0 .rdx).toNat

/-- What the function may write. -/
def WrF [Kraken.Labels] (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p ∨ FindMountG m0 p

/-- **The state between two walks**, RSP `d` above the frame's base. -/
structure Fm [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData)
    (d : Nat) (σ : RtState) (L : List Blk) (ex : List (Nat × BitVec 64)) (m : MachineData) : Prop where
  body : Body rt σ0 [] (WrF S m0) R m0 σ L m
  fr : Fr fsz d ex pu [] m0 m
  rbp : reg m .rbp = fb m0 + BitVec.ofNat 64 648

/-- The offsets of the frame's kept words. -/
def kept (ex : List (Nat × BitVec 64)) : List Nat := ex.map (·.1) ++ pu.map (·.2) ++ [fsz]

/-- The writes `lim` miss the kept words. -/
def missOk (ks : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  ks.all fun o ↦ decide (o ≤ fsz) && lim.all fun q ↦ q.1 != 0 || decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1)

/-- The kept words of a frame are above a call's return address. -/
abbrev keptOk (ex : List (Nat × BitVec 64)) : Bool := (kept ex).all fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)

/-- None of the kept words is in the frame's `n` bytes from `a`. -/
def freeOf (ex : List (Nat × BitVec 64)) (a n : Nat) : Bool :=
  (kept ex).all fun o ↦ decide (o + 8 ≤ a) || decide (a + n ≤ o)

/-- **What the run reaches**: its return, or a stop. -/
def Goal [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ',
    (Eff rt S σ0 σ' (FindMountG m0) [] [] m0 st.data ∧ WordAt st.data.dmem (reg m0 .rdi) 8 (2 ^ 64 - 2)) ∨
    ∃ q n i j, Eff rt S σ0 σ' (FindMountG m0) [] (bufBlk q n) m0 st.data ∧ n < 2 ^ 64 - 2 ∧
      VecAt st.data.dmem (reg m0 .rdi) q n n ∧ PathBack.PathOrd st.data.dmem q n ∧ i ≤ j ∧
      j ≤ (reg m0 .rdx).toNat ∧
      WordAt st.data.dmem (reg m0 .rdi + 24#64) 8 (reg m0 .rsi + BitVec.ofNat 64 i).toNat ∧
      WordAt st.data.dmem (reg m0 .rdi + 32#64) 8 (j - i)) ∨ TopoStop st

/-- A walk's environment. -/
abbrev fenv (m0 : MachineData) (Ws Rs : List Blk) (m : MachineData) (ret : BitVec 64) : Env := wenv fsz m0 Ws Rs m ret

/-- **What a leaf of a walk from `m` gives.** -/
structure FmLeaf [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData)
    (σ : RtState) (L : List Blk) (ex : List (Nat × BitVec 64)) (m : MachineData) (Ws : List Blk) (env : Env) (k : Nat)
    (lf : Leaf) (st : MachineState) : Prop where
  body : Body rt σ0 [] (WrF S m0) R m0 σ L st.data
  fm : ∀ d : Nat, lf.S.reg .rsp = some (.ptr 0 (d : Int)) → lf.S.reg .rbp = some (.ptr 0 648) →
    Fm rt S σ0 R m0 d σ L ex st.data
  hm : Match env lf.S st.data
  hc : CondsOk env lf.conds
  pc : lf.stop.Ok env k st
  /-- The runtime's memory and the function's blocks are as they were. -/
  zone : ∀ p, Zone σ0 [] m0 p → st.data.dmem.get? p = m.dmem.get? p
  /-- So is what is neither on the stack nor in the ranges `Ws` that the walk writes. -/
  off : ∀ p, ¬ scratchRet m0 S p → (∀ w ∈ Ws, ¬ InRange w.1 w.2 p) → st.data.dmem.get? p = m.dmem.get? p
  /-- So is what the leaf's own writes miss. -/
  same : ∀ lim, writesWithin lf.S lim = true → SameOutside env.mem0 st.data.dmem (InLim env lim)

/-- **What a call's return gives**, from `m1` at the callee's entry: the callee wrote `G` besides its blocks. -/
structure Bk [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData)
    (ex : List (Nat × BitVec 64)) (j : Nat) (G : BitVec 64 → Prop) (L' : List Blk) (m1 : MachineData) (σ' : RtState)
    (L2 : List Blk) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  fm : Fm rt S σ0 R m0 8 σ' L2 ex st.data
  sv : ∀ r, calleeSaved r = true → reg st.data r = reg m1 r
  blk : ∀ b ∈ L', ∀ p, InRange b.1 b.2 p → ¬ G p → st.data.dmem.get? p = m1.dmem.get? p

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
  {m0 m m1 m2 : MachineData} {ex ex' : List (Nat × BitVec 64)}

/-! ## The entry's facts -/

theorem Ent.keys (he : Ent rt S σ0 tb m0) : TopoKeys S σ0 tb m0 := he.io.2.1

theorem Ent.pre (he : Ent rt S σ0 tb m0) : RtPre rt S σ0 m0 := he.io.1.1.1

theorem Ent.stk (he : Ent rt S σ0 tb m0) : StackOk m0 S := he.pre.1

theorem Ent.random (he : Ent rt S σ0 tb m0) : RandomInit S σ0 m0 := he.keys.2.2.2.2.2.1

theorem Ent.img (he : Ent rt S σ0 tb m0) : TopoImage S σ0 tb m0 := he.keys.2.2.2.2.2.2.2

omit [Kraken.Labels] in
theorem no_blk (p : BitVec 64) : InBlks [] p → ¬ scratchRet m0 S p := fun h ↦ absurd h not_inBlks_nil

theorem osf_mem : ((Kraken.label! hrkOsFunctions).toBitVec, 8) ∈ hrkWrites := by simp [hrkWrites]

omit [Kraken.Labels] in
/-- A caller's byte is not in the zone. -/
theorem off_zone {a : BitVec 64} {n : Nat} (h : CallerBytes σ0 S m0 a n) {p : BitVec 64} (hp : InRange a n p) :
    (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 [] m0 p ∧ ¬ scratchRet m0 S p := by
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  exact ⟨h.1 i hi, fun h' ↦ h'.elim (h.2.2 i hi).1 fun h' ↦ h'.elim (not_isNone_of_isSome (h.1 i hi)) not_inBlks_nil,
    (h.2.2 i hi).2⟩

/-- `OS_FUNCTIONS` is the caller's. -/
theorem Ent.osf (he : Ent rt S σ0 tb m0) : CallerBytes σ0 S m0 (Kraken.label! hrkOsFunctions).toBitVec 8 := by
  obtain ⟨h1, h2, h3⟩ := he.keys.2.2.2.2.1 _ osf_mem
  exact ⟨h1, h2, fun i hi ↦ ⟨(h3 i hi).2, (h3 i hi).1⟩⟩

omit [Kraken.Labels] in
theorem scr_ret (h0 : StackOk m0 S) {p : BitVec 64} (hp : scratch m0 S p) : scratchRet m0 S p := by
  rw [scratch_iff h0.1] at hp
  rw [scratchRet_iff h0.1 h0.2.1]
  omega

/-- **The bytes the function writes** are its own to write. -/
theorem Ent.wr (he : Ent rt S σ0 tb m0) : WrOk σ0 [] m0 (WrF S m0) := by
  refine ⟨fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_⟩
  · rcases hp with hp | hp | hp
    · have hs := scr_ret he.stk hp
      exact ⟨stackOk_mapped he.stk hs, zone_off_stack he.pre no_blk hs⟩
    · exact ⟨(off_zone he.out.1.1 hp).1, (off_zone he.out.1.1 hp).2.1⟩
    · exact ⟨(off_zone he.osf hp).1, (off_zone he.osf hp).2.1⟩
  · rcases hp with hp | hp | hp
    · exact he.pre.2.2.2.2.2 l hl i hi (scr_ret he.stk hp)
    · exact he.out.1.2 l hl i hi hp
    · exact he.random.2.2.2.2.2.2.2.2.1 _ osf_mem l hl i hi hp

/-- **A region of the image** is off the stack, and no byte of it is the runtime's or written. -/
theorem Ent.img_still (he : Ent rt S σ0 tb m0) {r : Blk} (hr : r ∈ topoImageReads) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ Zone σ0 [] m0 p ∧ ¬ WrF S m0 p := by
  obtain ⟨h1, h2, h3⟩ := he.img.1 r hr
  obtain ⟨h4, h5, -, hs⟩ := h3 p hp
  obtain ⟨i, hi, hpi⟩ := inRange_off hp
  have h9 : (m0.dmem.get? p).isSome := hpi ▸ h1 i hi
  refine ⟨fun h ↦ h.elim h5 fun h ↦ h.elim (not_isNone_of_isSome h9) not_inBlks_nil, fun h ↦ ?_⟩
  rcases h with hq | hq | hq
  · exact h4 (scr_ret he.stk hq)
  · obtain ⟨j, hj, hpj⟩ := inRange_off hq
    exact he.out.2 j hj (hpj ▸ .inl ⟨r, hr, hp⟩)
  · exact hs ⟨_, mem_hrk osf_mem, hq⟩

/-- A region of the image, as a walk's range. -/
theorem Ent.img_win (he : Ent rt S σ0 tb m0) (hk : KeptOff (Zone σ0 [] m0) m0.dmem m.dmem) {r : Blk} (hr : r ∈ topoImageReads)
    (h0 : 0 < r.2) : Win S m0 m r := by
  obtain ⟨h1, h2, h3⟩ := he.img.1 r hr
  exact ⟨h0, fun i hi ↦ hk _ (he.img_still hr (Hrk.inRange_at h2 hi)).1 (h1 i hi), h2, fun i hi ↦ (h3 _ (Hrk.inRange_at h2 hi)).1⟩

/-- A region of the image is the caller's. -/
theorem Ent.img_cb (he : Ent rt S σ0 tb m0) {r : Blk} (hr : r ∈ topoImageReads) : CallerBytes σ0 S m0 r.1 r.2 := by
  obtain ⟨h1, h2, h3⟩ := he.img.1 r hr
  exact ⟨h1, h2, fun i hi ↦ ⟨(h3 _ (Hrk.inRange_at h2 hi)).2.1, (h3 _ (Hrk.inRange_at h2 hi)).1⟩⟩

/-- **A word of the image** is there throughout. -/
theorem Ent.img_word (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrF S m0) R m0 σ L m) {r : Blk}
    (hr : r ∈ topoImageReads) {o n v : Nat} (ho : o + n ≤ r.2)
    (hw : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v := by
  have hin : ∀ i < n, InRange r.1 r.2 (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add]
    exact Hrk.inRange_at (he.img.1 r hr).2.1 (by omega)
  exact hB.word hw (fun i hi ↦ (he.img_still hr (hin i hi)).1) fun i hi ↦ (he.img_still hr (hin i hi)).2

/-- Bytes of the image are there throughout. -/
theorem Ent.img_bytes (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrF S m0) R m0 σ L m) {a : BitVec 64} {n : Nat}
    (hr : (a, n) ∈ topoImageReads) {bs : List UInt8} (hn : bs.length ≤ n) (h : BytesAt m0.dmem a bs) :
    BytesAt m.dmem a bs := fun i hi ↦ by
  have hin : InRange a n (a + BitVec.ofNat 64 i) := Hrk.inRange_at (he.img.1 _ hr).2.1 (by omega)
  rw [hB.get_eq (he.img_still hr hin).1 (he.img_still hr hin).2]
  exact h i hi

/-- The GOT slot of one of `topoLibcSyms` is a region of the image. -/
theorem slot_img {l : Label} (hl : l ∈ topoLibcSyms) : (gotAddr l, 8) ∈ topoImageReads :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_append_left _ hl, rfl⟩))

/-- A constant that one of the setup's callees reads is a region of the image. -/
theorem callee_img {l : Label} {n : Nat} (hl : (l, n) ∈ topoImageCallees) :
    ((Kraken.label! l).toBitVec, n) ∈ topoImageReads :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(l, n), List.mem_append_right _ hl, rfl⟩)

/-- A constant that `perf_cores` reads is a region of the image. -/
theorem own_img {l : Label} {n : Nat} (hl : (l, n) ∈ topoImageOwn) :
    ((Kraken.label! l).toBitVec, n) ∈ topoImageReads :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(l, n), List.mem_append_left _ hl, rfl⟩)

/-- A slot of `topoLibcSyms` holds its function's address. -/
theorem Ent.libc_word (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrF S m0) R m0 σ L m) {l : Label}
    (hl : l ∈ topoLibcSyms) : WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  have h := he.img_word hB (slot_img hl) (o := 0) (n := 8) (Nat.le_refl 8)
    (v := (Kraken.label! l).toBitVec.toNat) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact he.img.2.1 l hl)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

/-- **A region that `hashmap_random_keys` reads**: off the stack, not the runtime's, not written. -/
theorem Ent.hrk_still (he : Ent rt S σ0 tb m0) {r : Blk} (hr : r ∈ hrkReads) (hm : Mapped m0.dmem r.1 r.2)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : ¬ Zone σ0 [] m0 p ∧ ¬ WrF S m0 p := by
  have hrr : r ∈ hrkRegions := List.mem_append_right _ hr
  obtain ⟨i, hi, hpi⟩ := inRange_off hp
  obtain ⟨-, h2⟩ := he.random.2.2.2.2.2.2.1 r hrr
  have h9 : (m0.dmem.get? p).isSome := hpi ▸ hm i hi
  refine ⟨fun h ↦ h.elim (hpi ▸ (h2 i hi).2) fun h ↦ h.elim (not_isNone_of_isSome h9) not_inBlks_nil, fun h ↦ ?_⟩
  rcases h with hq | hq | hq
  · exact (hpi ▸ (h2 i hi).1 : ¬ scratchRet m0 S p) (scr_ret he.stk hq)
  · obtain ⟨j, hj, hpj⟩ := inRange_off hq
    exact he.out.2 j hj (hpj ▸ .inr (.inl ⟨r, hrr, hp⟩))
  · have ha := he.random.2.2.2.2.2.1 _ osf_mem r hr
    have h3 : (Kraken.label! hrkOsFunctions).toBitVec.toNat ≤ p.toNat ∧
      p.toNat < (Kraken.label! hrkOsFunctions).toBitVec.toNat + 8 := (Sym.inRange_iff he.osf.2.1).mp hq
    have h4 := (Sym.inRange_iff (he.random.2.2.2.2.2.2.1 r hrr).1).mp hp
    unfold Apart at ha
    simp only at ha
    omega

/-- A region that `hashmap_random_keys` reads, as a walk's range, and a word of it. -/
theorem Ent.hrk_word (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrF S m0) R m0 σ L m) {r : Blk} (hr : r ∈ hrkReads)
    (hm : Mapped m0.dmem r.1 r.2) {o n v : Nat} (ho : o + n ≤ r.2)
    (hw : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v := by
  have h1 := (he.random.2.2.2.2.2.2.1 r (List.mem_append_right _ hr)).1
  have hin : ∀ i < n, InRange r.1 r.2 (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add]
    exact Hrk.inRange_at h1 (by omega)
  exact hB.word hw (fun i hi ↦ (he.hrk_still hr hm (hin i hi)).1) fun i hi ↦ (he.hrk_still hr hm (hin i hi)).2

@[inherit_doc Ent.hrk_word]
theorem Ent.hrk_win (he : Ent rt S σ0 tb m0) (hk : KeptOff (Zone σ0 [] m0) m0.dmem m.dmem) {r : Blk} (hr : r ∈ hrkReads)
    (hm : Mapped m0.dmem r.1 r.2) (h0 : 0 < r.2) : Win S m0 m r := by
  obtain ⟨h1, h2⟩ := he.random.2.2.2.2.2.2.1 r (List.mem_append_right _ hr)
  exact ⟨h0, fun i hi ↦ hk _ (he.hrk_still hr hm (Hrk.inRange_at h1 hi)).1 (hm i hi), h1, fun i hi ↦ (h2 i hi).1⟩

/-- The slot of one of `hrkLibcSyms`. -/
theorem Ent.hrk_slot (he : Ent rt S σ0 tb m0) (hB : Body rt σ0 [] (WrF S m0) R m0 σ L m) {l : Label}
    (hl : l ∈ hrkLibcSyms) :
    Win S m0 m (gotAddr l, 8) ∧ WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := by
  have hr : (gotAddr l, 8) ∈ hrkReads :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨l, List.mem_append_left _ hl, rfl⟩))
  have hw : WordAt m0.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := he.random.2.2.2.1.1 l hl
  refine ⟨he.hrk_win hB.kept hr hw.1 (Nat.succ_pos 7), ?_⟩
  have h := he.hrk_word hB hr hw.1 (o := 0) (n := 8) (Nat.le_refl 8) (v := (Kraken.label! l).toBitVec.toNat) (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hw)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

omit [Kraken.Labels] in
/-- A slot's word, as a walk knows it. -/
theorem slot_kn {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 (0 + i)) = some (byteOf x i) := by
  refine WordAt.bytes ?_
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact h

/-! ## A walk -/

/-- A walk's writes keep the words it misses. -/
theorem fr_miss {d d' : Nat} {Ws Rs : List Blk} {ret : BitVec 64} {S1 : SState}
    {lim : List (Nat × Nat × Nat)} (h : Fr fsz d ex pu [] m0 m) (h0 : StackOk m0 S) (hF : fsz ≤ S)
    (hW : ∀ w ∈ Ws, Win S m0 m w) (hm : Match (wenv fsz m0 Ws Rs m ret) S1 m1)
    (hs : SameOutside m.dmem m1.dmem (InLim (wenv fsz m0 Ws Rs m ret) lim))
    (hl : limOk fsz (Ws.map (·.2)) lim = true) (hms : missOk (kept ex) lim = true)
    (h1 : S1.reg .rsp = some (.ptr 0 (d' : Int))) : Fr fsz d' ex pu [] m0 m1 := by
  refine ⟨(hm.regs .rsp _ h1).trans (eval_ptr (sz := fsz + 8) rfl d'), fun q hq ↦ ?_, fun r hr ↦ (nomatch hr),
    hm.df.trans h.df⟩
  have hq1 : q.1 ∈ kept ex := by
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

end

section
variable [Host] {rt : Runtime} {S k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
  {m0 : MachineData} {ex ex' : List (Nat × BitVec 64)} {st : MachineState}

/-- **A walk** from a state of the body: `Ws` the ranges it writes besides the frame (`hin`: the function's), `Rs` the
ranges it only reads, `lim` its writes, which miss the words `ex'` that are kept; `bd` the bounds it takes. -/
theorem Fm.stepB {cuts : List Nat} {i j : Nat} {sizes ro : List Nat} {regs : List (Reg64 × Sym)}
    {labs : List (Label × Nat)} {kn : List Write} {al : List (Sym × Nat × Int)}
    {bd : List (Sym × Nat)}
    {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst sizes ro ((.rsp, .ptr 0 8) :: (.rbp, .ptr 0 648) :: regs) labs kn al bd) =
      some lv) (he : Ent rt S σ0 tb m0)
    (hS : fsz ≤ S) (hC : Fm rt S σ0 R m0 8 σ L ex st.data) (Ws Rs : List Blk) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true) (hro : ro = List.range' (Ws.length + 1) Rs.length)
    (hsz : RegionsOk sizes ((HashSet.fr fsz m0, fsz + 8) :: (Ws ++ Rs))) (hwin : ∀ r ∈ Ws ++ Rs, Win S m0 st.data r)
    (hpw : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hap : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2)
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((fenv m0 Ws Rs st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) =
      (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hb : AllOf (fun p ↦ (p.1.eval (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz (Ws.map (·.2)) lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') lim = true)
    (hin : ∀ w ∈ Ws, ∀ p, InRange w.1 w.2 p → WrF S m0 p) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st',
      FmLeaf rt S σ0 R m0 σ L ex' st.data Ws (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st := by
  have hWw : ∀ w ∈ Ws, Win S m0 st.data w := fun w hw ↦ hwin w (List.mem_append_left _ hw)
  have hwf := wenv_wf (ret := (Host.addrOf (k + j)).toBitVec) he.stk hS (hC.body.stack he.pre no_blk) hwin hpw hap
  refine wstep (j := j) hp hw hwf hpc hj hro hsz
    ⟨hC.fr.rsp, hC.rbp, hr⟩ hl hk ha hb lim hlim fun lf hlf st' h hk' hs ↦ mem_of_allOf cont hlf st' ?_
  obtain ⟨hm, hc, hpc'⟩ := h
  have hB : Body rt σ0 [] (WrF S m0) R m0 σ L st'.data :=
    hC.body.leaf he.wr he.stk hS hWw hk' hs hlo (Nat.le_refl _) (fun _ h ↦ .inl h) fun w hw p hp ↦ .inl (hin w hw p hp)
  refine ⟨hB, fun d hd hbp ↦ ⟨hB, fr_miss (hC.fr.sub hsub) he.stk hS hWw hm hs hlo hms hd,
    (hm.regs .rbp _ hbp).trans (eval_ptr (sz := fsz + 8) rfl 648)⟩, hm, hc, hpc', fun p hp ↦ hs p fun hq ↦ ?_,
    fun p hp hn ↦ hs p fun hq ↦ ?_, fun _ hl ↦ hm.sameOutside_within hwf hl⟩ <;> rcases inLim hlo hq with hq | ⟨w, hw,
        hq⟩
  · have h1 := he.stk.1
    refine zone_off_stack he.pre no_blk ((scratchRet_iff h1 he.stk.2.1).mpr ?_) hp
    rw [fr_toNat he.stk hS] at hq
    omega
  · exact (he.wr.1 p (hin w hw p ((Sym.inRange_iff (hWw w hw).2.2.1).mpr hq))).2 hp
  · have h1 := he.stk.1
    refine hp ((scratchRet_iff h1 he.stk.2.1).mpr ?_)
    rw [fr_toNat he.stk hS] at hq
    omega
  · exact hn w hw ((Sym.inRange_iff (hWw w hw).2.2.1).mpr hq)

@[inherit_doc Fm.stepB]
theorem Fm.step {cuts : List Nat} {i j : Nat} {sizes ro : List Nat} {regs : List (Reg64 × Sym)}
    {labs : List (Label × Nat)} {kn : List Write} {al : List (Sym × Nat × Int)}
    {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst sizes ro ((.rsp, .ptr 0 8) :: (.rbp, .ptr 0 648) :: regs) labs kn al []) =
      some lv) (he : Ent rt S σ0 tb m0)
    (hS : fsz ≤ S) (hC : Fm rt S σ0 R m0 8 σ L ex st.data) (Ws Rs : List Blk) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true) (hro : ro = List.range' (Ws.length + 1) Rs.length)
    (hsz : RegionsOk sizes ((HashSet.fr fsz m0, fsz + 8) :: (Ws ++ Rs))) (hwin : ∀ r ∈ Ws ++ Rs, Win S m0 st.data r)
    (hpw : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hap : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2)
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((fenv m0 Ws Rs st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) =
      (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz (Ws.map (·.2)) lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') lim = true)
    (hin : ∀ w ∈ Ws, ∀ p, InRange w.1 w.2 p → WrF S m0 p) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st',
      FmLeaf rt S σ0 R m0 σ L ex' st.data Ws (fenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  Fm.stepB hp hw he hS hC Ws Rs hpc hj hro hsz hwin hpw hap hr hl hk ha trivial lim hlim hlo hsub hms hin cont

/-- **A walk that writes its frame only**, and reads the ranges `Rs`. -/
theorem Fm.stepR {cuts : List Nat} {i j : Nat} {sizes ro : List Nat} {regs : List (Reg64 × Sym)}
    {labs : List (Label × Nat)} {kn : List Write} {al : List (Sym × Nat × Int)}
    {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst sizes ro ((.rsp, .ptr 0 8) :: (.rbp, .ptr 0 648) :: regs) labs kn al []) =
      some lv) (he : Ent rt S σ0 tb m0)
    (hS : fsz ≤ S) (hC : Fm rt S σ0 R m0 8 σ L ex st.data) (Rs : List Blk) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true) (hro : ro = List.range' 1 Rs.length)
    (hsz : RegionsOk sizes ((HashSet.fr fsz m0, fsz + 8) :: Rs)) (hwin : ∀ r ∈ Rs, Win S m0 st.data r)
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (fenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (fenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((fenv m0 [] Rs st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (fenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (fenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec) =
      (fenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz [] lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') lim = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st',
      FmLeaf rt S σ0 R m0 σ L ex' st.data [] (fenv m0 [] Rs st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  Fm.step hp hw he hS hC [] Rs hpc hj hro hsz hwin .nil (fun _ h ↦ nomatch h) hr hl hk ha lim hlim hlo hsub hms
    (fun _ h ↦ nomatch h) cont

/-- **A walk on the frame only.** -/
theorem Fm.step0 {cuts : List Nat} {i j : Nat} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [] [] [] []) = some lv)
    (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hC : Fm rt S σ0 R m0 8 σ L ex st.data) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz [] lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') lim = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st',
      FmLeaf rt S σ0 R m0 σ L ex' st.data [] (fenv m0 [] [] st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  Fm.stepR hp hw he hS hC [] hpc hj rfl ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial trivial (fun _ h ↦ nomatch h)
    trivial lim hlim hlo hsub hms cont

/-- **A walk on the frame that calls through the slot of `l`.** -/
theorem Fm.stepS {cuts : List Nat} {i j : Nat} {l : Label} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel l, 1)]
      [⟨1, 0, 8, .label l⟩] [] []) = some lv)
    (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hC : Fm rt S σ0 R m0 8 σ L ex st.data)
    (hs : Win S m0 st.data (gotAddr l, 8) ∧ WordAt st.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hpc : st.pc = Host.addrOf (k + i)) (hj : retsTo j lv = true)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz [] lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') lim = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', FmLeaf rt S σ0 R m0 σ L ex' st.data []
      (fenv m0 [] [(gotAddr l, 8)] st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
        Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  Fm.stepR hp hw he hS hC [(gotAddr l, 8)] hpc hj rfl ⟨rfl, rfl, trivial⟩
    (fun r hr ↦ by rw [List.mem_singleton] at hr; subst hr; exact hs.1) trivial ⟨rfl, trivial⟩
    (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact slot_kn hs.2) trivial lim hlim hlo hsub hms cont

/-- The slot of one of the runtime's functions. -/
theorem Fm.rt_slot {d : Nat} (hC : Fm rt S σ0 R m0 d σ L ex st.data) (he : Ent rt S σ0 tb m0) {l : Label}
    (hl : l ∈ runtimeSyms) :
    Win S m0 st.data (gotAddr l, 8) ∧ WordAt st.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat :=
  ⟨slot_win he.pre hC.body.at_ hl, (hC.body.at_.2.2.1 l hl).1⟩

end

/-! ## A call -/

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {R L L' tk gv : List Blk}
  {m0 m m1 m2 : MachineData} {ex ex' : List (Nat × BitVec 64)} {G : BitVec 64 → Prop} {d : Nat}

/-- **A stretch that only reads** keeps the state. -/
theorem Fm.kp {cl : List Reg64} (h : Fm rt S σ0 R m0 d σ L ex m) (hk : Kp cl m m1)
    (hr : cl.contains .rsp = false) (hb : cl.contains .rbp = false) : Fm rt S σ0 R m0 d σ L ex m1 :=
  ⟨h.body.congr hk.mem, ⟨(hk.regs .rsp hr).trans h.fr.rsp, fun q hq ↦ by rw [hk.mem]; exact h.fr.saved q hq,
    fun _ h ↦ (nomatch h), hk.df.trans h.fr.df⟩, (hk.regs .rbp hb).trans h.rbp⟩

/-- Other words of the frame. -/
theorem Fm.withFr (h : Fm rt S σ0 R m0 d σ L ex m) (hf : Fr fsz d ex' pu [] m0 m) : Fm rt S σ0 R m0 d σ L ex' m :=
  ⟨h.body, hf, h.rbp⟩

/-- One more known word. -/
theorem Fm.add (h : Fm rt S σ0 R m0 d σ L ex m) {o : Nat} {x : BitVec 64}
    (hw : WordAt m.dmem (fb m0 + BitVec.ofNat 64 o) 8 x.toNat) : Fm rt S σ0 R m0 d σ L ((o, x) :: ex) m :=
  h.withFr (h.fr.add hw)

/-- Fewer words. -/
theorem Fm.sub (h : Fm rt S σ0 R m0 d σ L ex m) (hs : ∀ q ∈ ex', q ∈ ex) : Fm rt S σ0 R m0 d σ L ex' m :=
  h.withFr (h.fr.sub hs)

/-- The bytes of one of the function's blocks. -/
theorem Fm.blkRd (h : Fm rt S σ0 R m0 d σ L ex m) {p : BitVec 64} {n : Nat} (hb : (p, n) ∈ L) : Rd m.dmem p n :=
  let hl := h.body.at_.2.1.2.2 _ (h.body.mem_live hb)
  ⟨hl.1, hl.2.1⟩

/-- A block's size, and its end. -/
theorem Fm.blk_lt (h : Fm rt S σ0 R m0 d σ L ex m) {p : BitVec 64} {n : Nat} (hb : (p, n) ∈ L) :
    n < 2 ^ 63 ∧ 0 < n ∧ p.toNat + n < 2 ^ 64 :=
  (h.body.at_.2.1.2.2 _ (h.body.mem_live hb)).2.2.2

/-- A part of one of the function's blocks, as a walk's range. -/
theorem Fm.blkWin (h : Fm rt S σ0 R m0 d σ L ex m) (he : Ent rt S σ0 tb m0) {p : BitVec 64} {n o k : Nat}
    (hb : (p, n) ∈ L) (hk : 0 < k) (ho : o + k ≤ n) : Win S m0 m (p + BitVec.ofNat 64 o, k) := by
  have h1 := h.blkRd hb
  have h2 := h1.sub ho (by have := (h.blk_lt hb).1; omega)
  refine ⟨hk, h2.1, h2.2, fun i hi hs ↦ ?_⟩
  have hi : i < k := hi
  rw [addr_add] at hs
  exact zone_off_stack he.pre no_blk hs (h.body.zone _ ⟨_, hb, Hrk.inRange_at h1.2 (show o + i < n by omega)⟩)

/-- **A part of a block of the function's, at a callee's entry.** -/
theorem Fm.blkCb (h : Fm rt S σ0 R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {p : BitVec 64}
    {n o k : Nat} (hb : (p, n) ∈ L) (ho : o + k ≤ n) : CallerBytes σ S' m (p + BitVec.ofNat 64 o) k := by
  obtain ⟨h1, h2, h3⟩ := h.body.blk (S' := S') he.pre no_blk h.fr.rsp0 hS hb
  have hn := (h.blk_lt hb).1
  refine ⟨fun i hi ↦ by rw [addr_add]; exact h1 _ (by omega), ?_, fun i hi ↦ by rw [addr_add]; exact h3 _ (by omega)⟩
  unfold NoWrap at h2 ⊢
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.le_of_lt (BitVec.isLt _)
  · rw [toNat_add_of_lt (by omega)]
    omega

/-- **The caller's bytes, at a callee's entry.** -/
theorem Fm.cb (h : Fm rt S σ0 R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {a : BitVec 64}
    {n : Nat} (hc : CallerBytes σ0 S m0 a n) : CallerBytes σ S' m a n :=
  h.body.callerBytes he.pre h.fr.rsp0 hS hc fun _ _ ↦ not_inBlks_nil

/-- The bytes of the frame. -/
theorem Fm.frameRd (h : Fm rt S σ0 R m0 d σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {o n : Nat}
    (ho : o + n ≤ fsz + 8) : Rd m.dmem (fb m0 + BitVec.ofNat 64 o) n := by
  have h0 : Rd m.dmem (fb m0) (fsz + 8) :=
    ⟨fun i hi ↦ h.body.stack he.pre no_blk _ (frame_scr he.stk hS hi), fr_noWrap he.stk hS⟩
  have hfz : fsz = 656 := rfl
  exact h0.sub ho (by omega)

omit [Kraken.Labels] in
/-- Two pieces of the frame with no byte in common. -/
theorem frame_miss (h0 : StackOk m0 S) (hF : fsz ≤ S) {a n o : Nat} (hn : 0 < n) (ha : a + n ≤ fsz + 8)
    (ho : o < fsz + 8) (h : o < a ∨ a + n ≤ o) :
    ¬ InRange (fb m0 + BitVec.ofNat 64 a) n (fb m0 + BitVec.ofNat 64 o) := by
  have h1 := fr_off h0 hF ho
  have h2 := fr_off h0 hF (o := a) (by omega)
  have h3 := h0.1
  have h4 := h0.2.1
  rw [Sym.inRange_iff (by rw [h2]; omega), h1, h2]
  omega

/-- Any word of the frame has a value. -/
theorem Fm.anyWord (h : Fm rt S σ0 R m0 d σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {o : Nat}
    (ho : o + 8 ≤ fsz + 8) : ∃ f : BitVec 64, WordAt m.dmem (fb m0 + BitVec.ofNat 64 o) 8 f.toNat := by
  have h1 := wordAt_self (h.frameRd he hS ho).1
  refine ⟨BitVec.ofNat 64 (wordOf m.dmem (fb m0 + BitVec.ofNat 64 o) 8), ?_⟩
  rw [nlit (Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide))]
  exact h1

/-- **A callee's entry.** -/
theorem Fm.callPre (h : Fm rt S σ0 R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) :
    CallPre rt S' σ m := by
  refine ⟨h.body.rtPre he.pre no_blk h.fr.rsp0 hS, h.fr.df, ?_⟩
  have h1 := he.stk.1
  have h2 := he.io.1.1.2.2
  have hfz : fsz = 656 := rfl
  rw [h.fr.rsp0, fr_toNat he.stk (by omega)]
  omega

/-- A callee's entry, with the blocks it takes. -/
theorem Fm.callOk (h : Fm rt S σ0 R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hL : L.Perm (tk ++ L')) : CallOk rt S' σ tk m :=
  h.body.callOk he.io.1 h.fr.rsp0 hS (by decide) h.fr.df hL

/-- **Bytes of the frame** handed to a callee. -/
theorem Fm.outOk (h : Fm rt S σ0 R m0 0 σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {o n : Nat}
    (h8 : 8 ≤ o) (hn : o + n ≤ fsz + 8) (hp : 0 < n) : OutOk σ S' m (fb m0 + BitVec.ofNat 64 o) n ∧
      ∀ i < n, ¬ InBlks L (fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
  frame_out (F := fsz) (S' := S') (o := o) (n := n) h.body he.pre no_blk h.fr.rsp0 hS h8 hp hn

/-- Bytes of the frame and one of the function's blocks are apart. -/
theorem Fm.frame_apart (h : Fm rt S σ0 R m0 d σ L ex m) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {o n : Nat}
    (hn : o + n ≤ fsz + 8) (hp : 0 < n) {p : BitVec 64} {c a k : Nat} (hb : (p, c) ∈ L) (hk : 0 < k) (ha : a + k ≤ c) :
    Apart (fb m0 + BitVec.ofNat 64 o) n (p + BitVec.ofNat 64 a) k := by
  have h1 := h.blkWin he hb hk ha
  refine apart_of_off hp hk (h.frameRd he hS hn).2 h1.2.2.1 fun i hi hq ↦ ?_
  obtain ⟨j, hj, hq⟩ := inRange_off hq
  refine h1.2.2.2 j hj ?_
  show scratchRet m0 S (p + BitVec.ofNat 64 a + BitVec.ofNat 64 j)
  rw [← hq, addr_add]
  exact frame_scr he.stk hS (by omega)

/-- **A block the function keeps stays as it is** through a call that does not write it. -/
theorem Fm.call_keeps (h : Fm rt S σ0 R m0 0 σ L ex m1) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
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
    rw [scratch_iff (by rw [h.fr.rsp0, fr_toNat he.stk hF]; omega), h.fr.rsp0, fr_toNat he.stk hF] at hq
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

/-- **A byte of the caller's stays as it is** through a call that does not write it. -/
theorem Fm.call_caller (h : Fm rt S σ0 R m0 0 σ L ex m1) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hL : L.Perm (tk ++ L')) {a : BitVec 64} {n : Nat}
    (hc : CallerBytes σ0 S m0 a n) {p : BitVec 64} (hp : InRange a n p) (hG : ¬ G p) :
    m2.dmem.get? p = m1.dmem.get? p := by
  have hF : fsz ≤ S := by omega
  obtain ⟨g1, g2, g3⟩ := off_zone hc hp
  refine e.post.2.2.2.1 p fun hq ↦ ?_
  rcases hq with hq | hq | (hq | ⟨b, hb, hq⟩) | hq
  · exact g2 (h.body.own p hq)
  · refine g3 ?_
    have h1 := he.stk.1
    rw [scratch_iff (by rw [h.fr.rsp0, fr_toNat he.stk hF]; omega), h.fr.rsp0, fr_toNat he.stk hF] at hq
    rw [scratchRet_iff h1 he.stk.2.1]
    omega
  · exact hG hq
  · exact g2 (h.body.zone p ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hq⟩)
  · exact not_isNone_of_isSome (h.body.kept p g2 g1) hq

end

section
variable [Host] {rt : Runtime} {S S' k j : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {R L L' tk gv : List Blk}
  {m0 : MachineData} {ex ex' : List (Nat × BitVec 64)} {G : BitVec 64 → Prop} {st st2 : MachineState}

/-- **A call's return**: the callee takes the blocks `tk` of `L`, gives `gv` and writes `G`, which misses the words
`ex'` that are kept. -/
theorem Fm.ret (h : Fm rt S σ0 R m0 0 σ L ex st.data) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hret : retOf st.data = Host.addrOf (k + j)) (hpc : st2.pc = retOf st.data)
    (hr : rspOf st2.data = rspOf st.data + 8#64) (e : Eff rt S' σ σ' G tk gv st.data st2.data) (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p → WrF S m0 p ∨ InBlks L p) (hsub : ∀ q ∈ ex', q ∈ ex) (hks : keptOk ex' = true)
    (hGf : ∀ o ∈ kept ex', ∀ i < 8, ¬ G (fb m0 + BitVec.ofNat 64 (o + i))) :
    Bk rt S k σ0 R m0 ex' j G L' st.data σ' (gv ++ L') st2 := by
  have hF : fsz ≤ S := by omega
  have htk : ∀ p, InBlks tk p → InBlks L p := fun p ⟨b, hb, hp⟩ ↦
    ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩
  have hscr : ∀ p, scratch st.data S' p → scratch m0 S p := fun p h' ↦ by
    have h1 := he.stk.1
    rw [scratch_iff (by rw [h.fr.rsp0, fr_toNat he.stk hF]; omega), h.fr.rsp0, fr_toNat he.stk hF] at h'
    rw [scratch_iff h1]
    omega
  refine ⟨hpc.trans hret, ⟨h.body.call e hL fun p hp ↦ hp.elim (hG p) fun h' ↦ .inl (.inl (hscr p h')),
    ⟨?_, fun q hq ↦ ?_, fun r hr ↦ (nomatch hr), e.df⟩, (e.post.1.1 .rbp rfl).trans h.rbp⟩, e.post.1.1,
    fun b hb p hp hg ↦ h.call_keeps he hS e hL hb hp hg⟩
  · rw [hr, h.fr.rsp0]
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
    exact call_avoid h.body he.pre no_blk h.fr.rsp0 hS htk (by omega) (by omega) (hGf _ hq1 i hi)

/-- The same for a callee that writes nothing of the function's. -/
theorem Fm.ret0 (h : Fm rt S σ0 R m0 0 σ L ex st.data) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hret : retOf st.data = Host.addrOf (k + j)) (hpc : st2.pc = retOf st.data)
    (hr : rspOf st2.data = rspOf st.data + 8#64) (e : Eff rt S' σ σ' NoG tk gv st.data st2.data)
    (hL : L.Perm (tk ++ L')) (hks : keptOk ex = true) : Bk rt S k σ0 R m0 ex j NoG L' st.data σ' (gv ++ L') st2 :=
  h.ret he hS hret hpc hr e hL (fun _ h ↦ h.elim) (fun _ h ↦ h) hks fun _ _ _ _ h ↦ h

/-- The same for a callee that writes the frame's `n` bytes from `a`. -/
theorem Fm.retF (h : Fm rt S σ0 R m0 0 σ L ex st.data) (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hret : retOf st.data = Host.addrOf (k + j)) (hpc : st2.pc = retOf st.data)
    (hr : rspOf st2.data = rspOf st.data + 8#64) {a n : Nat}
    (e : Eff rt S' σ σ' (InRange (fb m0 + BitVec.ofNat 64 a) n) tk gv st.data st2.data)
    (hL : L.Perm (tk ++ L')) (hsub : ∀ q ∈ ex', q ∈ ex) (hks : keptOk ex' = true) (hn : 0 < n) (ha : a + n ≤ fsz)
    (hf : freeOf ex' a n = true) :
    Bk rt S k σ0 R m0 ex' j (InRange (fb m0 + BitVec.ofNat 64 a) n) L' st.data σ' (gv ++ L') st2 := by
  have hF : fsz ≤ S := by omega
  refine h.ret he hS hret hpc hr e hL (fun p hp ↦ ?_) hsub hks fun o ho i hi ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := inRange_off hp
    have h1 := he.stk.1
    refine .inl (.inl ?_)
    rw [addr_add, scratch_iff h1, fr_off he.stk hF (by omega)]
    omega
  · have h1 := List.all_eq_true.mp hf o ho
    have h2 := List.all_eq_true.mp hks o ho
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
    exact frame_miss he.stk hF hn (by omega) (by omega) (by omega)

/-- A contract whose run may stop, from a state at its entry. -/
theorem stop_apply {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : TopoOrStop entry P Q) (hpc : st.pc = entry) (hP : P st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧
      Q st.data st'.data) ∨ TopoStop st') st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  exact h m hP

end

/-! ## Calls that write their stack only -/

section
variable [Kraken.Labels] {rt : Runtime} {S' : Nat} {σ : RtState} {m m1 : MachineData}

/-- A call that writes its stack only. -/
theorem eff_scratch (h : CallPre rt S' σ m) (hn : NoEffectPost S' m m1) (hd : m1.df = false) :
    Eff rt S' σ σ NoG [] [] m m1 := by
  have hW : WrOk σ [] m (scratch m S') := ⟨fun p hp ↦ ⟨stackOk_mapped h.1.1 (scr_ret h.1.1 hp),
    zone_off_stack h.1 (fun _ h ↦ absurd h not_inBlks_nil) (scr_ret h.1.1 hp)⟩,
    fun l hl i hi hp ↦ h.1.2.2.2.2.2 l hl i hi (scr_ret h.1.1 hp)⟩
  have hl : σ.live.Perm ([] ++ σ.live) := List.Perm.refl _
  exact ((Body.start h.1 hl).write hW hn.2.2 hn.1 fun _ h ↦ .inl h).eff hl (.refl _) (fun _ h ↦ .inl h) hn.2.1 hd

/-- A call that writes its stack and `G`, the caller's bytes. -/
theorem eff_writes {G : BitVec 64 → Prop} (h : CallPre rt S' σ m) (hs : Saved m m1)
    (hm : SameOutside m.dmem m1.dmem fun p ↦ scratch m S' p ∨ G p) (hd : m1.df = false)
    (hG : ∀ p, G p → (m.dmem.get? p).isSome ∧ ¬ σ.own p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ G (gotAddr l + BitVec.ofNat 64 i)) : Eff rt S' σ σ G [] [] m m1 := by
  have hW : WrOk σ [] m fun p ↦ scratch m S' p ∨ G p := ⟨fun p hp ↦ hp.elim
    (fun hp ↦ ⟨stackOk_mapped h.1.1 (scr_ret h.1.1 hp),
      zone_off_stack h.1 (fun _ h ↦ absurd h not_inBlks_nil) (scr_ret h.1.1 hp)⟩)
    fun hp ↦ ⟨(hG p hp).1, fun hz ↦ hz.elim (hG p hp).2 fun hz ↦
      hz.elim (not_isNone_of_isSome (hG p hp).1) not_inBlks_nil⟩,
    fun l hl i hi hp ↦ hp.elim (fun hp ↦ h.1.2.2.2.2.2 l hl i hi (scr_ret h.1.1 hp)) (hg l hl i hi)⟩
  have hl : σ.live.Perm ([] ++ σ.live) := List.Perm.refl _
  exact ((Body.start h.1 hl).write hW hs.2 hm fun _ h ↦ .inl h).eff hl (.refl _) (fun _ h ↦ h) hs.1 hd

/-- A call that std does not repeat. -/
theorem once_eff {G : BitVec 64 → Prop} (h : OncePost rt S' σ G m m1) : ∃ σ', Eff rt S' σ σ' G [] [] m m1 := by
  obtain ⟨⟨σ', h1, h2, h3, h4⟩, h5⟩ := h
  exact ⟨σ', rtPost_mono h1 (fun _ h ↦ .inl h) fun _ h ↦ h.elim, fun p hp ↦ (h2 p hp).imp id .inl,
    fun R hR ↦ ⟨[], by rw [h3]; exact hR⟩, fun _ hb ↦ (nomatch hb), h4, h5, fun _ h ↦ .inl (h3 ▸ h)⟩

/-! ## The open file -/

variable {M : MountInfo rt} {fd : BitVec 32} {bs : List UInt8} {tk gv : List Blk} {G : BitVec 64 → Prop} {σ' : RtState}

theorem with_ok (h : CallOk rt S' σ tk m) (hr : M.Rest σ m.dmem fd bs) : CallOk (M.with fd bs) S' σ tk m :=
  ⟨⟨⟨h.1.1.1, ⟨h.1.1.2.1, hr⟩, h.1.1.2.2⟩, h.1.2⟩, h.2⟩

theorem with_eff (h : Eff (M.with fd bs) S' σ σ' G tk gv m m1) :
    Eff rt S' σ σ' G tk gv m m1 ∧ M.Rest σ' m1.dmem fd bs :=
  ⟨⟨⟨h.post.1, h.post.2.1.1, h.post.2.2⟩, h.own, h.live, h.fresh, h.hole, h.df, h.new⟩, h.post.2.1.2⟩

end

section
variable [Host] {rt : Runtime} {S k : Nat} {σ0 σ : RtState} {R L : List Blk}
  {m0 m : MachineData} {ex : List (Nat × BitVec 64)} {Ws : List Blk} {env : Env} {lf : Leaf} {st : MachineState}

/-- A walk leaves the rest of the open file. -/
theorem FmLeaf.rest {M : MountInfo rt} {fd : BitVec 32} {bs : List UInt8}
    (h : FmLeaf rt S σ0 R m0 σ L ex m Ws env k lf st) (hr : M.Rest σ m.dmem fd bs) : M.Rest σ st.data.dmem fd bs :=
  M.frame _ _ _ _ _ hr fun p hp ↦ h.zone p (h.body.own p hp)

/-- A walk leaves the bytes of a block. -/
theorem FmLeaf.bytes (h : FmLeaf rt S σ0 R m0 σ L ex m Ws env k lf st) {p : BitVec 64} {n o : Nat} {T : List UInt8}
    (hb : (p, n) ∈ L) (ho : o + T.length ≤ n) (ht : BytesAt m.dmem (p + BitVec.ofNat 64 o) T) :
    BytesAt st.data.dmem (p + BitVec.ofNat 64 o) T := fun i hi ↦ by
  have h1 := (h.body.at_.2.1.2.2 _ (h.body.mem_live hb)).2.1
  rw [h.zone _ (h.body.zone _ ⟨_, hb, by rw [addr_add]; exact Hrk.inRange_at h1 (show o + i < n by omega)⟩)]
  exact ht i hi

/-- A word that a leaf wrote to the frame. -/
theorem FmLeaf.word {Rs : List Blk} {ret : BitVec 64}
    (h : FmLeaf rt S σ0 R m0 σ L ex m Ws (fenv m0 Ws Rs m ret) k lf st) (o : Nat) (v : Sym) {x : BitVec 64}
    (ho : o + 8 ≤ fsz + 8)
    (hw : ((List.range 8).all fun i ↦ decide (findWrite 0 (o + i) lf.S.mem = some (v, i))) = true) (hv : v.eval (fenv
        m0 Ws Rs m ret) = x) : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 x.toNat := by
  have h1 := word_written h.hm (r := 0) (o := o) (n := 8) (b := fb m0) (sz := fsz + 8) rfl ho (v := v)
    (fun i hi ↦ of_decide_eq_true (List.all_eq_true.mp hw i (List.mem_range.mpr hi)))
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rwa [hv] at h1

end

/-- A text through a call that leaves its bytes. -/
theorem bytes_keep {d d' : DataMem} {p : BitVec 64} {n o : Nat} {T : List UInt8} (hn : NoWrap p n)
    (ho : o + T.length ≤ n) (ht : BytesAt d (p + BitVec.ofNat 64 o) T)
    (hk : ∀ q, InRange p n q → d'.get? q = d.get? q) : BytesAt d' (p + BitVec.ofNat 64 o) T := fun i hi ↦ by
  rw [hk _ (by rw [addr_add]; exact Hrk.inRange_at hn (show o + i < n by omega))]
  exact ht i hi

end

end ProverAsm.Runtime.Topo.Mount
