module

public import ProverAsm.Whir.X64.Ring.Start
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Bus.X64.LayoutTables.Heap
public import ProverAsm.Runtime.DispatchRt
public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Heavy

/-!
# The ring switch's entry state, from the opening's

`ring_pre_of_open`: `RingPre` at `openRingLoc` (directive 86 of `open_batch_mixed_whir_stacked`) holds in a state `m`
that the function's prefix reaches from an entry state `m0` of its contract (`Statement.Whir.X64.OpenPre`), given the
prefix's frame facts (`OpenRingFrame`): RSP `18056` below the entry's (six pushes and the `18008`-byte frame), memory
changed only in those `18056` bytes and kept mapped, the direction flag clear, the frame word `280` the entry's RDI,
the frame word `104` and RBX the `RingSwitchOpen`'s claims' buffer and count. The prefix calls nothing, so the
runtime's state is the entry's.

Three facts come as hypotheses until `OpenPre` states them (the diff `drafts/c10-openpre-frame.diff`, with the
operator): the entry's stack and return slot are off every live heap block (`StackOffLive`) and hold no byte of the
workers' scratches, and the `tls_index` of `IN_TASK@TLSLD` does not wrap around. `FragmentFrame` asks the first two
of the frame, and `RingPre` the third.

A byte off the entry's stack and return slot keeps its value (`get_eq`); the arguments' regions, the read-only data,
the GOT slots, the pool's workers' array and the bytes a dispatch reads are such bytes (`OpenPre`'s `Regions`,
`TablesAt`, `GotOffStack`, `SharedApart`). The frame's bytes are entry stack bytes (`srOf`), so none of the
runtime's, of a scratch or of a live block.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir

@[expose] public section

/-- **The prefix's frame facts at the ring switch's start** `m`, from the entry `m0` of
`open_batch_mixed_whir_stacked`: RSP `18056` below the entry's; memory changed only in the `18056` bytes from RSP
(the pushes and the frame) and kept mapped; the direction flag clear; the frame word `280` the entry's RDI (the
`ProverState`); the frame word `104` and RBX the words `8` and `16` of the `RingSwitchOpen` (the entry's second
stack argument): its claims' buffer and count. -/
structure OpenRingFrame (m0 m : MachineData) : Prop where
  rsp : rspOf m = rspOf m0 - BitVec.ofNat 64 18056
  same : SameOutside m0.dmem m.dmem (InRange (rspOf m) 18056)
  kept : Kept m0.dmem m.dmem
  df : m.df = false
  ps : frameWord m 280 = (reg m0 .rdi).toNat
  claims : frameWord m 104 = wordOf m0.dmem (off (BitVec.ofNat 64 (stackArg m0 2)) 8) 8
  count : (reg m .rbx).toNat = wordOf m0.dmem (off (BitVec.ofNat 64 (stackArg m0 2)) 16) 8

/-! ## Bytes -/

theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem toNat_addN {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem inRange_off {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- Bytes `k` to `k + n'` of a range of `n` bytes none of which is in `X`. -/
theorem clear_off {X : BitVec 64 → Prop} {a : BitVec 64} {n k n' : Nat}
    (h : ∀ i < n, ¬ X (a + BitVec.ofNat 64 i)) (hk : k + n' ≤ n) :
    ∀ i < n', ¬ X (off a k + BitVec.ofNat 64 i) := fun i hi => by
  have := h (k + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

section
variable {d0 d : DataMem} {X : BitVec 64 → Prop}

theorem bytesAt_keep (hE : ∀ q, ¬ X q → d.get? q = d0.get? q) {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d0 a bs) (hx : ∀ i < bs.length, ¬ X (a + BitVec.ofNat 64 i)) : BytesAt d a bs :=
  fun i hi => (hE _ (hx i hi)).trans (h i hi)

theorem usizeAt_keep (hE : ∀ q, ¬ X q → d.get? q = d0.get? q) {a : BitVec 64} {n : Nat}
    (h : UsizeAt d0 a n) (hx : ∀ i < 8, ¬ X (a + BitVec.ofNat 64 i)) : UsizeAt d a n := by
  have hl : (LeanVM.Protocol.KeccakHash.wordBytes n.toUInt64).length = 8 := by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  exact ⟨h.1, bytesAt_keep hE h.2 fun i hi => hx i (by rw [hl] at hi; exact hi)⟩

theorem vecAt_keep (hE : ∀ q, ¬ X q → d.get? q = d0.get? q) {a ptr : BitVec 64} {len : Nat}
    (h : VecAt d0 a ptr len) (hx : ∀ i < 24, ¬ X (a + BitVec.ofNat 64 i)) : VecAt d a ptr len := by
  obtain ⟨cap, h0, h8, h16, hr⟩ := h
  exact ⟨cap, usizeAt_keep hE h0 fun i hi => hx i (by omega),
    usizeAt_keep hE h8 (clear_off (k := 8) (n' := 8) hx (by omega)),
    usizeAt_keep hE h16 (clear_off (k := 16) (n' := 8) hx (by omega)), hr⟩

theorem esAt_keep (hE : ∀ q, ¬ X q → d.get? q = d0.get? q) {a : BitVec 64} {xs : List E}
    (h : EsAt d0 a xs) (hx : ∀ i < 24 * xs.length, ¬ X (a + BitVec.ofNat 64 i)) : EsAt d a xs :=
  ⟨h.1, bytesAt_keep hE h.2 fun i hi => hx i (by
    rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length] at hi; exact hi)⟩

theorem ringOpenAt_keep (hE : ∀ q, ¬ X q → d.get? q = d0.get? q) {a : BitVec 64} {b : RingBufs} {offset : Nat}
    {point sHat : List E} (h : RingOpenAt d0 a b offset point sHat)
    (ha : ∀ i < 32, ¬ X (a + BitVec.ofNat 64 i)) (hc : ∀ i < 48, ¬ X (b.claims + BitVec.ofNat 64 i))
    (hp : ∀ i < 24 * point.length, ¬ X (b.point + BitVec.ofNat 64 i))
    (hs : ∀ i < 24 * sHat.length, ¬ X (b.slices + BitVec.ofNat 64 i)) : RingOpenAt d a b offset point sHat :=
  ⟨vecAt_keep hE h.1 fun i hi => ha i (by omega), usizeAt_keep hE h.2.1 (clear_off (k := 24) (n' := 8) ha (by omega)),
    ⟨vecAt_keep hE h.2.2.1.1 fun i hi => hc i (by omega), esAt_keep hE h.2.2.1.2 hp⟩,
    ⟨vecAt_keep hE h.2.2.2.1 (clear_off (k := 24) (n' := 24) hc (by omega)), esAt_keep hE h.2.2.2.2 hs⟩⟩

end

/-! ## The ring switch's entry state -/

section
variable [Kraken.Labels]

/-- **`RingPre` at `openRingLoc` from `OpenPre`** and the prefix's frame facts, with `S` bytes of stack below the
frame, `8 ≤ S` and `S + 18056 ≤ S0`; the three facts `OpenPre` does not yet state are hypotheses (`hlive`, `hscr`,
`hnwT`). -/
theorem ring_pre_of_open {rt : Runtime} {S0 S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64}
    {sc : Scratches} {a : OpenArgs} {m0 m : MachineData}
    (h : OpenPre rt S0 σ T pool wp tb cell sc a m0)
    (hlive : StackOffLive σ (rspOf m0 - BitVec.ofNat 64 S0) (S0 + 8))
    (hscr : ∀ p, scratchRet m0 S0 p → ¬ InRegions (sc.regions T) p)
    (hnwT : NoWrap (addrOf inTaskTlsIndexLabel) 16)
    (hS8 : 8 ≤ S) (hS : S + 18056 ≤ S0) (hF : OpenRingFrame m0 m) :
    RingPre rt S σ T pool wp cell (addrOf inTaskTlsIndexLabel) sc openRingLoc a.sponge a.ringBufs
      (ringBlock a.μ a.layout) a.point a.slices m := by
  obtain ⟨hRt, -, hal, -, ⟨-, hRc, hTb, hAT, hRS, -, -, hTm, -, -, hGS⟩, -, hrdi, hPs, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hring, hRing, -, -, hsl, -, -, -, -, -, -, hReg, -, hSA⟩ := h
  have hst := hRt.1
  have hS0 := hst.1
  have hr8 := hst.2.1
  have hrl := (rspOf m0).isLt
  have e0 : (rspOf m0 - BitVec.ofNat 64 S0).toNat = (rspOf m0).toNat - S0 := Fragment.sub_toNat hS0
  have hm : (rspOf m).toNat = (rspOf m0).toNat - 18056 := by
    rw [hF.rsp]; exact Fragment.sub_toNat (by omega)
  have eS : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 18056 - S := by
    rw [Fragment.sub_toNat (by omega), hm]
  have ef : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m0).toNat - 18056 - 8 := by
    rw [Fragment.sub_toNat (by omega), hm]
  -- the entry's stack and return slot, by address
  have srOf : ∀ q : BitVec 64, (rspOf m0).toNat - S0 ≤ q.toNat → q.toNat < (rspOf m0).toNat + 8 →
      scratchRet m0 S0 q := fun q h1 h2 => by
    unfold scratchRet
    rw [inRange_iff (by rw [e0]; omega), e0]
    omega
  have mappedM : ∀ q : BitVec 64, (rspOf m0).toNat - S0 ≤ q.toNat → q.toNat < (rspOf m0).toNat + 8 →
      (m.dmem.get? q).isSome := fun q h1 h2 => by
    obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S0) (a := q) (n := S0 + 8)
      (by rw [e0]; exact h1) (by rw [e0]; omega)
    exact hF.kept _ (hst.2.2 j hj)
  have srSub : ∀ q, scratchRet m S q → scratchRet m0 S0 q := fun q hq => by
    unfold scratchRet at hq
    rw [inRange_iff (by rw [eS]; omega), eS] at hq
    exact srOf q (by omega) (by omega)
  -- a byte off the entry's stack keeps its value
  have hE : ∀ q, ¬ scratchRet m0 S0 q → m.dmem.get? q = m0.dmem.get? q := fun q hq =>
    hF.same q fun hin => by
      rw [inRange_iff (by omega)] at hin
      exact hq (srOf q (by omega) (by omega))
  have offByte : ∀ {b : BitVec 64} {n : Nat}, OffStack m0 S0 b n → ∀ i < n,
      ¬ scratchRet m0 S0 (b + BitVec.ofNat 64 i) := fun ho i hi =>
    Fragment.not_scratchRet_of_offStack hst ho (inRange_off hi)
  have offSub : ∀ {b : BitVec 64} {n : Nat}, OffStack m0 S0 b n → OffStack m S b n := fun ho => ⟨ho.1, by
    have h2 := ho.2
    unfold Apart at h2 ⊢
    rw [e0] at h2
    rw [eS]
    omega⟩
  -- a frame slot, `o` to `o + n` above RSP
  have slotN : ∀ {o n : Nat}, o + n ≤ 18008 → (frameAt m o).toNat = (rspOf m0).toNat - 18056 + o := fun ho => by
    show (rspOf m + BitVec.ofNat 64 _).toNat = _
    rw [toNat_addN (by omega), hm]
  have slotSr : ∀ {o n : Nat}, o + n ≤ 18008 → ∀ q, InRange (frameAt m o) n q → scratchRet m0 S0 q :=
    fun {o n} ho q hq => by
      rw [inRange_iff (by rw [slotN ho]; omega), slotN ho] at hq
      exact srOf q (by omega) (by omega)
  have slotOff : ∀ {o n : Nat}, 8 ≤ o → o + n ≤ 18008 → OffStack m S (frameAt m o) n := fun {o n} h8 ho => ⟨by
    unfold NoWrap; rw [slotN ho]; omega, by unfold Apart; rw [slotN ho, eS]; omega⟩
  have slotApart : ∀ {o n : Nat} {b : BitVec 64} {k : Nat}, o + n ≤ 18008 → OffStack m0 S0 b k →
      Apart b k (frameAt m o) n := fun {o n b k} ho hb => by
    have h2 := hb.2
    unfold Apart at h2 ⊢
    rw [e0] at h2
    rw [slotN ho]
    omega
  have slotOwn : ∀ {o n : Nat}, o + n ≤ 18008 → ∀ i < n, ¬ σ.own (frameAt m o + BitVec.ofNat 64 i) :=
    fun ho i hi => hRt.2.2.2.1 _ (slotSr ho _ (inRange_off hi))
  have slotGot : ∀ {o n : Nat}, o + n ≤ 18008 → GotApart (frameAt m o) n := fun ho l hl i hi hin =>
    hRt.2.2.2.2.2 l hl i hi (slotSr ho _ hin)
  -- the arguments' regions
  have regMem : ∀ {r}, r ∈ a.regions → r ∈ a.regions ++ a.owned ++ a.psBufs.blocks := fun hr =>
    List.mem_append_left _ (List.mem_append_left _ hr)
  have clr : ∀ r ∈ a.regions, ∀ i < r.2, ¬ scratchRet m0 S0 (r.1 + BitVec.ofNat 64 i) := fun r hr =>
    offByte (hReg.1 r (regMem hr)).1
  have cPs : ∀ i < 288, ¬ scratchRet m0 S0 (a.ps + BitVec.ofNat 64 i) :=
    clr (a.ps, proverStateBytes) (by simp [OpenArgs.regions])
  have cRing : ∀ i < 32, ¬ scratchRet m0 S0 (a.ring + BitVec.ofNat 64 i) :=
    clr (a.ring, ringOpenBytes) (by simp [OpenArgs.regions])
  have cCl : ∀ i < 48, ¬ scratchRet m0 S0 (a.ringBufs.claims + BitVec.ofNat 64 i) :=
    clr (a.ringBufs.claims, ringClaimBytes) (by simp [OpenArgs.regions])
  have cPt : ∀ i < 24 * a.point.length, ¬ scratchRet m0 S0 (a.ringBufs.point + BitVec.ofNat 64 i) :=
    clr (a.ringBufs.point, 24 * a.point.length) (by simp [OpenArgs.regions])
  have cSl : ∀ i < 24 * a.slices.length, ¬ scratchRet m0 S0 (a.ringBufs.slices + BitVec.ofNat 64 i) :=
    clr (a.ringBufs.slices, 24 * a.slices.length) (by simp [OpenArgs.regions])
  -- the frame words
  have psw : frameWord m 280 = a.ps.toNat := hF.ps.trans (congrArg BitVec.toNat hrdi)
  have eps : openRingLoc.ps m = a.ps := by
    show BitVec.ofNat 64 (frameWord m 280) = a.ps
    rw [psw]; exact ofNat_toNat' _
  have hq : ∀ i < 8, ¬ InRange (rspOf m) 18056 (off (rspOf m) 18072 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InRange
    rw [BitVec.add_assoc, BitVec.add_comm (rspOf m), BitVec.add_sub_cancel, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have ea : off (rspOf m) 18072 = off (rspOf m0) (8 * 2) := by
    show rspOf m + BitVec.ofNat 64 18072 = rspOf m0 + BitVec.ofNat 64 (8 * 2)
    rw [hF.rsp, show (18072 : Nat) = 18056 + 8 * 2 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  have ringw : frameWord m 18072 = a.ring.toNat := by
    unfold frameWord
    rw [wordOf_congr (d' := m0.dmem) (a := off (rspOf m) 18072) (n := 8) fun i hi => hF.same _ (hq i hi), ea]
    exact hring
  have hr' : BitVec.ofNat 64 (frameWord m 18072) = a.ring := by rw [ringw]; exact ofNat_toNat' _
  have ering : openRingLoc.ring m = a.ring := hr'
  -- the regions
  have hargsEq : openRingLoc.args a.ringBufs a.point a.slices m =
      [(a.ps, proverStateBytes), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes),
        (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)] := by
    unfold RingLoc.args; rw [eps, ering]
  have hregsEq : openRingLoc.regions a.ringBufs a.point a.slices m =
      [(a.ps, proverStateBytes), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes),
        (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)] ++
        [(frameAt m 232, 24), (frameAt m 5248, coordinateWeightsBytes)] := by
    show openRingLoc.args a.ringBufs a.point a.slices m ++
      [(frameAt m 232, 24), (frameAt m 5248, coordinateWeightsBytes)] = _
    rw [hargsEq]
  have argSub : List.Sublist [(a.ps, proverStateBytes), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes),
      (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)] a.regions :=
    .cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (List.nil_sublist _)))))))))
  have argMem : ∀ {r}, r ∈ [(a.ps, proverStateBytes), (a.ring, ringOpenBytes), (a.ringBufs.claims, ringClaimBytes),
      (a.ringBufs.point, 24 * a.point.length), (a.ringBufs.slices, 24 * a.slices.length)] → r ∈ a.regions :=
    fun hr => argSub.subset hr
  -- the read-only data
  have hlenRc : Statement.Keccak.rcBytes.length = 192 := by rfl
  have hrcT : (Statement.Keccak.rcLabel, Statement.Keccak.rcBytes) ∈ openTables ++ calleeTables :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.Mem.head _)))
  have hrcB : Statement.BufAt m0 S0 Statement.TranscriptTier.rcAddr 192 := by
    have h := (hTb _ hrcT).2
    have h' : Statement.BufAt m0 S0 Statement.TranscriptTier.rcAddr Statement.Keccak.rcBytes.length := h
    rwa [hlenRc] at h'
  have offRo : ∀ r ∈ ringRodata, OffStack m0 S0 r.1 r.2 := fun r hr => by
    rcases List.mem_append.mp hr with ht | hr
    · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ht
      have hb := (hTb t (List.mem_append_left _ ht')).2
      exact ⟨hb.2.1, hb.2.2⟩
    · rw [List.mem_singleton] at hr
      subst hr
      exact ⟨hrcB.2.1, hrcB.2.2⟩
  have roTab : ∀ r ∈ ringRodata, r ∈ Statement.tableRegions (openTables ++ calleeTables) := fun r hr => by
    rcases List.mem_append.mp hr with ht | hr
    · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ht
      exact List.mem_map.mpr ⟨t, List.mem_append_left _ ht', rfl⟩
    · rw [List.mem_singleton] at hr
      subst hr
      refine List.mem_map.mpr ⟨_, hrcT, ?_⟩
      show ((Kraken.label! Statement.Keccak.rcLabel).toBitVec, Statement.Keccak.rcBytes.length) = _
      rw [hlenRc]
  have roApart : ∀ r ∈ ringRodata, ∀ r' ∈ a.regions, Apart r.1 r.2 r'.1 r'.2 := fun r hr r' hr' => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (roTab r hr)
    have hx := hAT r' (List.mem_append_left _ (regMem hr')) t ht
    show Apart (Kraken.label! t.1).toBitVec t.2.length r'.1 r'.2
    unfold Apart at hx ⊢
    omega
  -- the pool's memory and the bytes a dispatch reads
  have hW : ∀ q, InRange wp (workerBytes * T) q → m.dmem.get? q = m0.dmem.get? q := fun q hq =>
    hE q (hSA.2.2.2 q (Or.inl (Or.inr (Or.inl hq)))).1
  have poolBack : ∀ q, PoolMem pool wp T m.dmem q → PoolMem pool wp T m0.dmem q := fun q hq =>
    (ProverX64V3Clmul.Runtime.poolMem_congr hW q).mp hq
  refine ⟨⟨⟨by omega, by omega, fun i hi => mappedM _ ?_ ?_⟩, rt.inv_frame σ _ _ hRt.2.1 fun p hp =>
      hE p fun hs => hRt.2.2.2.1 p hs hp,
    ⟨hRt.2.2.1.1, hRt.2.2.1.2.1, fun b hb => ⟨fun i hi => hF.kept _ ((hRt.2.2.1.2.2 b hb).1 i hi),
      (hRt.2.2.1.2.2 b hb).2⟩⟩, fun p hp => hRt.2.2.2.1 p (srSub p hp),
    ⟨fun l hl => ⟨⟨fun i hi => by rw [hE _ (hRt.2.2.2.2.2 l hl i hi)]; exact (hRt.2.2.2.2.1.1 l hl).1.1 i hi,
        (wordOf_congr fun i hi => hE _ (hRt.2.2.2.2.2 l hl i hi)).trans (hRt.2.2.2.2.1.1 l hl).1.2⟩,
      (hRt.2.2.2.2.1.1 l hl).2⟩, hRt.2.2.2.2.1.2⟩,
    fun l hl i hi hs => hRt.2.2.2.2.2 l hl i hi (srSub _ hs)⟩,
    by rw [hm]; omega, hF.df,
    bytesAt_keep hE hRc fun i hi => offByte ⟨hrcB.2.1, hrcB.2.2⟩ i (by rw [hlenRc] at hi; exact hi),
    ProverAsm.Bus.X64.LayoutTables.tablesAt_below (fun t ht => hTb t (List.mem_append_left _ ht)) hS0
      (n := 18056) hS hF.rsp fun t ht i hi =>
        hE _ (offByte ⟨(hTb t (List.mem_append_left _ ht)).2.2.1, (hTb t (List.mem_append_left _ ht)).2.2.2⟩ i hi),
    fun r hr => ⟨fun i hi => hF.kept _ ((hRS r (List.mem_append_left _ (roTab r hr))).1 i hi), fun i hi =>
      ⟨((hRS r (List.mem_append_left _ (roTab r hr))).2 i hi).1, fun hp =>
        ((hRS r (List.mem_append_left _ (roTab r hr))).2 i hi).2 (poolBack _ hp)⟩⟩,
    ?_, ?_, hsl, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, fun i hi => hF.kept _ (hTm i hi), hnwT⟩
  -- the stack's bytes are mapped
  · rw [toNat_addN (by rw [eS]; omega), eS]; omega
  · rw [toNat_addN (by rw [eS]; omega), eS]; omega
  -- the sponge
  · rw [eps]
    obtain ⟨bs, hsb, hb⟩ := hPs.1
    exact ⟨bs, hsb, bytesAt_keep hE hb fun i hi => cPs i (by
      rw [NativeProver.Transcript.length_stateBytes hsb] at hi; exact Nat.lt_of_lt_of_le hi (by decide))⟩
  -- the `RingSwitchOpen`
  · rw [ering]
    exact ringOpenAt_keep hE hRing cRing cCl cPt cSl
  -- the results' bytes
  · intro i hi
    show (m.dmem.get? (frameAt m 232 + BitVec.ofNat 64 i)).isSome
    have h1 := slotN (o := 232) (n := 24) (by decide)
    have h2 : (frameAt m 232 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 18056 + 232 + i := by
      rw [toNat_addN (by rw [h1]; omega), h1]
    exact mappedM _ (by rw [h2]; omega) (by rw [h2]; omega)
  · intro i hi
    show (m.dmem.get? (frameAt m 5248 + BitVec.ofNat 64 i)).isSome
    have hi' : i < 4608 := hi
    have h1 := slotN (o := 5248) (n := 4608) (by decide)
    have h2 : (frameAt m 5248 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 18056 + 5248 + i := by
      rw [toNat_addN (by rw [h1]; omega), h1]
    exact mappedM _ (by rw [h2]; omega) (by rw [h2]; omega)
  -- the regions and the read-only data
  · rw [hregsEq]
    refine ⟨⟨fun r hr => ?_, List.pairwise_append.mpr ⟨(hReg.2.sublist
      ((argSub.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _))), ?_, ?_⟩⟩, ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨ho, hno, hga⟩ := hReg.1 r (regMem (argMem hr))
        exact ⟨offSub ho, hno, hga⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨slotOff (o := 232) (n := 24) (by decide) (by decide), slotOwn (o := 232) (n := 24) (by decide),
            slotGot (o := 232) (n := 24) (by decide)⟩
        · exact ⟨slotOff (o := 5248) (n := 4608) (by decide) (by decide),
            slotOwn (o := 5248) (n := 4608) (by decide), slotGot (o := 5248) (n := 4608) (by decide)⟩
    · refine List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩
      simp only [List.mem_singleton] at hr
      subst hr
      show Apart (frameAt m 232) 24 (frameAt m 5248) 4608
      unfold Apart
      rw [slotN (o := 232) (n := 24) (by decide), slotN (o := 5248) (n := 4608) (by decide)]
      omega
    · intro r hr r' hr'
      have ho := (hReg.1 r (regMem (argMem hr))).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      have hx : Apart r.1 r.2 r'.1 r'.2 := by
        rcases hr' with rfl | rfl
        · exact slotApart (o := 232) (n := 24) (by decide) ho
        · exact slotApart (o := 5248) (n := 4608) (by decide) ho
      exact hx
    · intro r hr
      refine ⟨offSub (offRo r hr), fun r' hr' => ?_⟩
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact roApart r hr r' (argMem hr')
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        have hx : Apart r.1 r.2 r'.1 r'.2 := by
          rcases hr' with rfl | rfl
          · exact slotApart (o := 232) (n := 24) (by decide) (offRo r hr)
          · exact slotApart (o := 5248) (n := 4608) (by decide) (offRo r hr)
        exact hx
  -- the enclosing frame
  · show FragmentFrame σ pool wp cell T sc S 18008
      (openRingLoc.regions a.ringBufs a.point a.slices m ++ ringRodata) m
    have fIn : ∀ q, InRange (rspOf m - BitVec.ofNat 64 8) (18008 + 8) q → scratchRet m0 S0 q := fun q hq => by
      rw [inRange_iff (by rw [ef]; omega), ef] at hq
      exact srOf q (by omega) (by omega)
    have hgo : ∀ q, DispatchReads pool wp T cell m.dmem q → DispatchReads pool wp T cell m0.dmem q :=
      fun q hq => Or.imp_left (poolBack q) hq
    refine ⟨by rw [hm]; omega, by unfold NoWrap; rw [hm]; omega, fun i hi => mappedM _ ?_ ?_,
      fun i hi => ⟨hRt.2.2.2.1 _ (fIn _ (inRange_off hi)), hscr _ (fIn _ (inRange_off hi))⟩,
      ⟨fun q hq => hSA.1 q (poolBack q hq), hSA.2.1, hSA.2.2.1, fun q hq => ?_⟩,
      fun l hl i hi hin => hRt.2.2.2.2.2 l hl i hi (fIn _ hin),
      fun p hp => hscr p (srSub p hp), fun b hb => ?_⟩
    · rw [toNat_addN (by rw [hm]; omega), hm]; omega
    · rw [toNat_addN (by rw [hm]; omega), hm]; omega
    · obtain ⟨hns, hno, hga, hnr⟩ := hSA.2.2.2 q (hgo q hq)
      have hg : Statement.TranscriptTier.GrindShared pool wp T tb cell m0.dmem q := by
        rcases DispatchReads.panic_or_shared (hgo q hq) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      have hnt := (hGS q hg).1
      refine ⟨fun hs => hns (srSub q hs), hno, hga, ?_⟩
      rintro ⟨r, hr, hin⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact hnr ⟨r, List.mem_append_left _ hr, hin⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hns (fIn q hin)
        · rw [hregsEq] at hr
          rcases List.mem_append.mp hr with hr | hr
          · rcases List.mem_append.mp hr with hr | hr
            · exact hnr ⟨r, List.mem_append_right _ (regMem (argMem hr)), hin⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact hns (slotSr (o := 232) (n := 24) (by decide) q hin)
              · exact hns (slotSr (o := 5248) (n := 4608) (by decide) q hin)
          · exact hnt ⟨r, List.mem_append_left _ (List.mem_cons_of_mem _ (roTab r hr)), hin⟩
    · have hx := hlive b hb
      unfold Apart at hx ⊢
      rw [e0] at hx
      rw [ef]
      omega
  -- the frame apart from the arguments and the read-only data
  · show RegionsApart [(rspOf m, 18008)] (openRingLoc.args a.ringBufs a.point a.slices m ++ ringRodata)
    rintro p ⟨_, hx, hin⟩ ⟨r, hr, hin'⟩
    rw [List.mem_singleton] at hx
    subst hx
    dsimp only at hin
    have hsr : scratchRet m0 S0 p := by
      rw [inRange_iff (by rw [hm]; omega), hm] at hin
      exact srOf p (by omega) (by omega)
    rw [hargsEq] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact Fragment.not_scratchRet_of_offStack hst (hReg.1 r (regMem (argMem hr))).1 hin' hsr
    · exact Fragment.not_scratchRet_of_offStack hst (offRo r hr) hin' hsr
  -- the live-ins
  · show frameWord m 104 = wordOf m.dmem (off (BitVec.ofNat 64 (frameWord m 18072)) 8) 8
    rw [hF.claims, hring, ofNat_toNat', hr']
    exact wordOf_congr fun i hi => (hE _ (clear_off (k := 8) (n' := 8) cRing (by omega) i hi)).symm
  · show (reg m .rbx).toNat = wordOf m.dmem (off (BitVec.ofNat 64 (frameWord m 18072)) 16) 8
    rw [hF.count, hring, ofNat_toNat', hr']
    exact wordOf_congr fun i hi => (hE _ (clear_off (k := 16) (n' := 8) cRing (by omega) i hi)).symm

end

end

end ProverAsm.Whir.X64.Ring

#guard_axioms ProverAsm.Whir.X64.Ring.ring_pre_of_open
