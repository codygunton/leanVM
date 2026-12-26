module

public import ProverAsm.Bus.X64.Products.R.Push
public import ProverAsm.Bus.X64.Products.BL.Step
public import ProverAsm.Transcript.X64Tier.Grown

/-!
# `gkr::prove_products_with`: the proof's block regrown

At a lane store (`R.ln0`, `R.ln2`) with fewer than 24 bytes free in the proof's block, the leaf
stores the root and calls `do_reserve_and_handle(&mut ps.proof.buf, len, 24)` (`ReserveSpec`), which
returns at `R.rv0`, `R.rv2` (`ln_rv`). The call takes back the proof's old block and hands out one
of at least `len + 24` bytes (`GrownPost`); the old block is the extra memory it may change
(`rt_callEffE`'s `E`), the proof's header and the old block what it is given (`G`).

- `heap_apart`: a standard cut's base regions and `IN_TASK`'s byte hold no byte of the heap of a
  call;
- `live0_not_freed`: a block live at the entry that the call may not take holds no byte the
  runtime owned, that was not data memory or that the call may free then;
- `PsAt.grown`: the `ProverState` after the call, its proof in the new block.
-/

namespace ProverAsm.Bus.X64.Products.R

open ProverAsm.Commit.X64 (toNat_sub_ofNat InRange.exists)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverAsm.Statement.RawVec (ReservePreFor RawVecAt)
open ProverAsm.Transcript.X64Tier (liveSwap_of_grown bytesVecAt_of_grown pairwise_mem
  not_inRange_of_apart InRange.of_off Disjoint.cons Disjoint.sublist Disjoint.head_apart FsAt.keep VecHdrAt.keep
  BytesAt.keep)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- A `Vec`'s block, if any: at its pointer, `size` bytes per element of its capacity, nonempty. -/
theorem block_pos {v : TranscriptTier.VecHdr} {size : Nat} (hs : 0 < size) {b : BitVec 64 × Nat}
    (hb : b ∈ v.block size) : b = (v.ptr, size * v.cap.toNat) ∧ 0 < b.2 := by
  unfold TranscriptTier.VecHdr.block at hb
  split at hb
  · cases hb
  · next hne =>
    obtain rfl := List.mem_singleton.mp hb
    have : v.cap.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    exact ⟨rfl, Nat.mul_pos hs (Nat.pos_of_ne_zero this)⟩

/-- Disjoint regions `x :: rest` with disjoint regions `N` inserted after `x`, each apart from `x`
and from `rest`. -/
theorem disjoint_insert {x : TranscriptTier.Region} {N rest : List TranscriptTier.Region}
    (h : TranscriptTier.Disjoint (x :: rest)) (hN : TranscriptTier.Disjoint N)
    (hx : ∀ c ∈ N, Apart x.1 x.2 c.1 c.2) (hr : ∀ c ∈ N, ∀ r ∈ rest, Apart c.1 c.2 r.1 r.2) :
    TranscriptTier.Disjoint (x :: (N ++ rest)) := by
  obtain ⟨hnw, hpw⟩ := h
  rw [List.pairwise_cons] at hpw
  refine ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_append.mpr ⟨hN.2, hpw.2, hr⟩⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hnw _ (List.mem_cons_self ..)
    · rcases List.mem_append.mp hr with hr | hr
      · exact hN.1 r hr
      · exact hnw r (List.mem_cons_of_mem _ hr)
  · rcases List.mem_append.mp hr with hr | hr
    · exact hx r hr
    · exact hpw.1 r hr

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A standard cut's base regions and `IN_TASK`'s byte hold no byte of the heap of a call**:
memory a call may change at the entry or a block it may free (the regions below 24 data memory at
the entry, none of the runtime's and none of the outer memory's but the stack's, off the heap;
`IN_TASK`'s byte, `task_not_heapy`). -/
theorem heap_apart (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} (htask : (A.regions g)[24]? = some (g taskG, 1))
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    (hgt : g taskG = sc.tbs 0 + addrOf inTaskDtpoffLabel) {r : Nat} (hr : r < 25) {b : BitVec 64} {n : Nat}
    (hbr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬(RtMem σ0 T sc.lines m0.dmem (b + BitVec.ofNat 64 i) ∨ InRegions (freedB a) (b + BitVec.ofNat 64 i)) := by
  intro hx
  have heapy : Heapy σ0 m0 T sc a (b + BitVec.ofNat 64 i) := by
    rcases hx with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (line_blocks h)))
    · exact .inr (.inr (.inl (freed_regions h)))
  rcases Nat.lt_or_ge r 24 with hr24 | hr24
  · by_cases h89 : r = 8 ∨ r = 9
    · exact stack_not_heapy hpre hS hAs hA.fixed hA.p.1 (.inr h89) hbr hi heapy
    have hnb : r ∉ A.born := fun h' => by rcases hAborn r h' with h | h | h <;> omega
    obtain ⟨hmap, hown0⟩ := Std.old hpre hS hAs (fun r' hr' => by rcases hAborn r' hr' with h | h | h <;> omega)
      hA hr24 hbr hi
    rcases hx with (h | h | h) | h
    · exact hown0 h
    · rw [Option.isNone_iff_eq_none.mp h] at hmap
      cases hmap
    · exact hA.outer r b n hbr hnb i hi (Out.line (line_blocks h))
    · exact hA.outer r b n hbr hnb i hi (.inr (.inr (.inl h)))
  · obtain rfl : r = 24 := by omega
    have e : (A.envAt k g st.data).regions[24]? = some (g taskG, 1) := htask
    rw [e] at hbr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
    obtain rfl : i = 0 := by omega
    rw [hgt, BitVec.add_zero] at heapy
    exact task_not_heapy hpre heapy

/-- **A block live at the entry that the call may not take** (none of the blocks it may free, no
entry line) holds no byte the runtime owned at the entry, that was not data memory then, or that the
call may free (`ProductsArgs.freed`): those blocks are live at the entry too, and apart from it. -/
theorem live0_not_freed (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    {b : BitVec 64 × Nat} (hb : b ∈ σ0.live) (hf : b ∉ freedB a) (hl : b ∉ sc.blocks T) {i : Nat} (hi : i < b.2) :
    ¬(σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) ∨
      a.freed T sc (b.1 + BitVec.ofNat 64 i)) := by
  have hla := (pre_rt hpre).2.2.1
  rintro (h | h | ⟨r, hr, hx⟩)
  · exact hla.1 b hb i hi h
  · have := (hla.2.2 b hb).1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  have hrl : r ∈ σ0.live ∧ r ≠ b := by
    simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact ⟨hpre.2.2.2.2.2.2.1 r hr, fun e => hf (e ▸ List.mem_append_left _ hr)⟩
    · exact ⟨(hpre.2.2.2.2.2.2.2.2.1.1.2.1.2.1 r hr).1, fun e => hf (e ▸ List.mem_append_right _ hr)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      refine ⟨(hpre.2.2.2.1.1.2.2.2.1 j (List.mem_range.mp hj)).2.1 ?_,
        fun e => hl (e ▸ List.mem_map.mpr ⟨j, hj, rfl⟩)⟩
      unfold InRange lineBlock at hx
      dsimp only at hx
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hx; omega
  have hap := pairwise_mem hla.2.1 hrl.1 hb hrl.2
  have hap' : Apart r.1 r.2 b.1 b.2 := hap.elim id ProverAsm.Commit.X64.Apart.symm
  exact not_both (hla.2.2 r hrl.1).2.1 (hla.2.2 b hb).2.1 hap' hx (inRange_add_self hi)

/-- **The `ProverState` after `do_reserve_and_handle`** on its proof (`GrownPost`), the runtime from
`σ` to `σ'` along the call (`RtAtM`), memory changed from `d1` to `d2` only in `W`, which misses
every byte none of the runtime's, off the stack, outside the proof's header and old block, and data
memory (`hW`): its proof's bytes in the new block (`bytesVecAt_of_grown`), which the old one is or
the call handed out (`Moved`), apart from the `ProverState` and its other blocks; those kept live
(`LiveSwap`). -/
theorem PsAt.grown (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    {σ σ' : RtState} {d1 d2 : MachineData} {sp : Sponge} {bytes : List UInt8} {pv pv' : TranscriptTier.VecHdr}
    (hP : TranscriptTier.ProverStateAt σ d1.dmem (reg m0 .rdx) sp (a.ps.proof ++ bytes) a.ps.openings
      { a.ps.heap with proof := pv })
    (hprov : pv.block 1 = a.ps.proofBlock ∨ ∀ b ∈ pv.block 1, Handed S σ0 σ (a.freed T sc) m0 d1 b.1 b.2)
    (hrc : TranscriptTier.RcAt d1.dmem) (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (hk0 : Kept m0.dmem d1.dmem) {W : BitVec 64 → Prop} (hso : SameOutside d1.dmem d2.dmem W)
    (hk : Kept d1.dmem d2.dmem)
    (hW : ∀ y, ¬σ.own y → ¬scratchRet m0 S y → ¬InRange (reg m0 .rdx + BitVec.ofNat 64 240) 16 y →
      ¬InRegions (pv.block 1) y → (d1.dmem.get? y).isSome → ¬W y)
    (hla' : LiveApart σ' d2.dmem) (hswap : TranscriptTier.LiveSwap σ σ' (pv.block 1) (pv'.block 1))
    (hraw : RawVecAt d2.dmem (reg m0 .rdx + BitVec.ofNat 64 240) pv')
    (hroom : (a.ps.proof ++ bytes).length ≤ pv'.cap.toNat) (hbl : TranscriptTier.BlocksLive σ' d2.dmem (pv'.block 1))
    (hby : BytesAt d2.dmem pv'.ptr (bytesOf d1.dmem pv.ptr (1 * (a.ps.proof ++ bytes).length)))
    (hmoved : TranscriptTier.Moved Sr σ σ' d1 d2 (pv.block 1) (pv'.block 1)) :
    PsAt S σ0 m0 T sc a σ' (reg m0 .rdx) sp bytes d2 := by
  have hmapP := ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hP
  obtain ⟨hfs, hpf, hoh, hol, hsl, hslots, hdj⟩ := hP
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw3 : NoWrap (reg m0 .rdx) 288 := (region_ok hpre hps).1
  have unm : ∀ y, (d1.dmem.get? y).isNone → Unm m0 y := fun y h => by
    unfold Unm
    cases h0 : m0.dmem.get? y
    · rfl
    · have := hk0 y (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  let ob := a.ps.heap.openings.block TranscriptTier.vecSize
  let sl := a.ps.heap.slots.flatMap (·.block 1)
  have e : ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks = pv.block 1 ++ (ob ++ sl) :=
    List.append_assoc _ _ _
  have e' : ({ a.ps.heap with proof := pv' } : TranscriptTier.PsHeap).blocks = pv'.block 1 ++ (ob ++ sl) :=
    List.append_assoc _ _ _
  rw [e] at hdj hmapP
  have hpw := (List.pairwise_append.mp (List.pairwise_cons.mp hdj.2).2).2.2
  /- the `ProverState`'s bytes but its proof's header -/
  have hpsW : ∀ i < 288, (i < 240 ∨ 256 ≤ i) → ¬W (reg m0 .rdx + BitVec.ofNat 64 i) := by
    intro i hi hi'
    have hin : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 i) := inRange_add_self hi
    have hx : InRegions (a.regions m0) (reg m0 .rdx + BitVec.ofNat 64 i) := ⟨_, hps, hin⟩
    refine hW _ (psRc_not_own hpre hrt (.inl hin)) (regions_not_stack hpre hx) ?_ ?_
      (hk0 _ (regionsRc_mapped hpre ⟨_, List.mem_append_left _ hps, hin⟩))
    · unfold NoWrap at hnw3
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)]
      omega
    · rintro ⟨c, hc, hxc⟩
      exact not_both hnw3 (hdj.1 c (List.mem_cons_of_mem _ (List.mem_append_left _ hc)))
        (Disjoint.head_apart hdj c (List.mem_append_left _ hc)) hin hxc
  /- the other blocks: live, the entry's, apart from the proof's old block -/
  have hpos : ∀ b ∈ ob ++ sl, 0 < b.2 := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact (block_pos (by decide) hb).2
    · obtain ⟨v, -, hb⟩ := List.mem_flatMap.mp hb
      exact (block_pos (by decide) hb).2
  have hlive : ∀ b ∈ ob ++ sl, b ∈ σ.live := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact (hol b hb).1
    · obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ((hslots i (hsl ▸ hi) hi).2.1 b hb).1
  have hkeep : ∀ b ∈ ob ++ sl, b ∈ σ'.live := fun b hb => (hswap b).mpr (.inl ⟨hlive b hb, fun hc =>
    absurd (ProverAsm.Transcript.X64Tier.apart_self (hpw b hc b hb)) (Nat.pos_iff_ne_zero.mp (hpos b hb))⟩)
  have hheap : ∀ b ∈ ob ++ sl, ∀ y, InRange b.1 b.2 y → ¬W y := by
    intro b hb y hy
    obtain ⟨i, hi, rfl⟩ := InRange.exists hy
    have hent : b ∈ a.ps.heap.blocks := by
      rcases List.mem_append.mp hb with hb | hb
      · exact List.mem_append_left _ (List.mem_append_right _ hb)
      · exact List.mem_append_right _ hb
    have hb' : b ∈ pv.block 1 ++ (ob ++ sl) := List.mem_append_right _ hb
    have hin := inRange_add_self (a := b.1) hi
    refine hW _ (hrt.2.1.1.1 b (hlive b hb) i hi) (regions_not_stack hpre ⟨b, by
        simp only [ProductsArgs.regions, List.mem_append]
        exact .inl (.inr (List.mem_cons_of_mem _ hent)), hin⟩) (fun h => ?_) (fun ⟨c, hc, hxc⟩ => ?_)
      (hmapP b (List.mem_cons_of_mem _ hb') i hi)
    · exact not_both hnw3 (hdj.1 b (List.mem_cons_of_mem _ hb')) (Disjoint.head_apart hdj b hb')
        (InRange.of_off (m := 288) h (by decide) hnw3) hin
    · exact not_both (hdj.1 c (List.mem_cons_of_mem _ (List.mem_append_left _ hc)))
        (hdj.1 b (List.mem_cons_of_mem _ hb')) (hpw c hc b hb) hxc hin
  /- the new block: apart from the `ProverState` and the other blocks -/
  have hnew : ∀ c ∈ pv'.block 1, ∀ r ∈ (reg m0 .rdx, TranscriptTier.psSize) :: (ob ++ sl),
      Apart c.1 c.2 r.1 r.2 := by
    intro c hc r hr
    have hr' : r ∈ (reg m0 .rdx, TranscriptTier.psSize) :: (pv.block 1 ++ (ob ++ sl)) := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hr)
    rcases hmoved with heq | hh
    · have hc0 : c ∈ pv.block 1 := heq ▸ hc
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ProverAsm.Commit.X64.Apart.symm (Disjoint.head_apart hdj c (List.mem_append_left _ hc0))
      · exact hpw c hc0 r hr
    · obtain ⟨-, -, hby'⟩ := hh c hc
      have hrpos : 0 < r.2 := by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (by decide : 0 < 288)
        · exact hpos r hr
      refine LayoutTables.apart_of_sep (Q := fun y => σ.own y ∨ (d1.dmem.get? y).isNone ∨ InRegions (pv.block 1) y)
        (block_pos (by decide) hc).2 hrpos (fun i hi => (hby' i hi).1) fun i hi hq => ?_
      have hm := hmapP r hr' i hi
      rcases List.mem_cons.mp hr with rfl | hr
      · have hin : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 i) := inRange_add_self hi
        rcases hq with h | h | ⟨c0, hc0, hxc⟩
        · exact psRc_not_own hpre hrt (.inl hin) h
        · rw [Option.isNone_iff_eq_none.mp h] at hm
          cases hm
        · exact not_both hnw3 (hdj.1 c0 (List.mem_cons_of_mem _ (List.mem_append_left _ hc0)))
            (Disjoint.head_apart hdj c0 (List.mem_append_left _ hc0)) hin hxc
      · rcases hq with h | h | ⟨c0, hc0, hxc⟩
        · exact hrt.2.1.1.1 r (hlive r hr) i hi h
        · rw [Option.isNone_iff_eq_none.mp h] at hm
          cases hm
        · exact not_both (hdj.1 c0 (List.mem_cons_of_mem _ (List.mem_append_left _ hc0)))
            (hdj.1 r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))) (hpw c0 hc0 r hr) hxc
            (inRange_add_self hi)
  have hlen : (a.ps.proof ++ bytes).length ≤ pv.cap.toNat := hpf.1.2.2.2
  have hvs : TranscriptTier.vecSize = 24 := rfl
  refine ⟨pv', ⟨FsAt.keep hfs hso fun i hi => hpsW i (by
      have : ProverAsm.Statement.Transcript.stateSize = 240 := rfl
      omega) (.inl (by
      have : ProverAsm.Statement.Transcript.stateSize = 240 := rfl
      omega)),
    bytesVecAt_of_grown hraw hbl hby hpf.2.2 (ProverAsm.Transcript.X64Tier.WordAt.keep hpf.1.2.2.1 hso fun i hi => by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, addr_add]
        exact hpsW _ (by show 240 + (16 + i) < 288; omega) (.inr (by show 256 ≤ 240 + (16 + i); omega))) hroom,
    VecHdrAt.keep hoh hso fun i hi => by
      rw [addr_add]
      exact hpsW _ (by rw [hvs] at hi; show 264 + i < 288; omega) (.inr (by show 256 ≤ 264 + i; omega)),
    fun b hb => ⟨hkeep b (List.mem_append_left _ hb), fun i hi => hk _ ((hol b hb).2.1 i hi), (hol b hb).2.2⟩,
    hsl, fun i hi hi' => ?_, ?_⟩, ?_, BytesAt.keep hrc hso fun i hi => ?_⟩
  · -- an opening: its header in the openings' block, its bytes in its own
    obtain ⟨hh, hlv, hby'⟩ := hslots i hi hi'
    refine ⟨VecHdrAt.keep hh hso fun j hj => ?_, fun b hb => ⟨hkeep b (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hb⟩)), fun j hj => hk _ ((hlv b hb).2.1 j hj),
      (hlv b hb).2.2⟩, BytesAt.keep hby' hso fun j hj => ?_⟩
    · rw [addr_add]
      have hlt : i < a.ps.heap.openings.cap.toNat := Nat.lt_of_lt_of_le hi hoh.2.2.2
      obtain ⟨b, hb, hx⟩ := vec_byte (size := TranscriptTier.vecSize) (len := i + 1) hlt (by
        show TranscriptTier.vecSize * i + j < TranscriptTier.vecSize * (i + 1)
        rw [hvs] at hj ⊢
        omega)
      exact hheap b (List.mem_append_left _ hb) _ hx
    · obtain ⟨b, hb, hx⟩ := vec_byte (size := 1) (len := a.ps.openings[i].length) (i := j) hh.2.2.2 (by omega)
      exact hheap b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hb⟩)) _ hx
  · -- the blocks: the new one apart from the rest
    rw [e']
    refine disjoint_insert ⟨fun r hr => hdj.1 r ?_, ?_⟩ ⟨fun c hc => (hbl c hc).2.2, ?_⟩
      (fun c hc => ProverAsm.Commit.X64.Apart.symm (hnew c hc _ (List.mem_cons_self ..)))
      fun c hc r hr => hnew c hc r (List.mem_cons_of_mem _ hr)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hr)
    · exact List.pairwise_cons.mpr ⟨fun r hr => Disjoint.head_apart hdj r (List.mem_append_right _ hr),
        (List.pairwise_append.mp (List.pairwise_cons.mp hdj.2).2).2.1⟩
    · unfold TranscriptTier.VecHdr.block
      split <;> simp
  · -- the new block: the old one, or one the call handed out
    rcases hmoved with heq | hh
    · rcases hprov with he | hh0
      · exact .inl (heq.trans he)
      refine .inr fun b hb => ?_
      obtain ⟨hm, hnw, hby'⟩ := hh0 b (heq ▸ hb)
      exact ⟨fun i hi => hk _ (hm i hi), hnw, fun i hi =>
        ⟨(hby' i hi).1, hla'.1 b (hbl b hb).1 i hi, (hby' i hi).2.2⟩⟩
    refine .inr fun b hb => ?_
    obtain ⟨hm, hnw, hby'⟩ := hh b hb
    refine ⟨hm, hnw, fun i hi => ?_⟩
    obtain ⟨h1, h2, -⟩ := hby' i hi
    have hhp : (RtMem σ0 T sc.lines m0.dmem (b.1 + BitVec.ofNat 64 i) ∨
        InRegions (freedB a) (b.1 + BitVec.ofNat 64 i)) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) := by
      rcases h1 with h | h | h
      · exact .inl (hrt.2.2 _ h)
      · exact .inr (unm _ h)
      · exact .inl (proof_heap hpre hprov h).1
    refine ⟨?_, h2, ?_⟩
    · rcases hhp with ((h | h | ⟨j, hj, h⟩) | ⟨r, hr, h⟩) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), h⟩)
      · exact .inr (.inr ⟨r, List.mem_append_left _ hr, h⟩)
      · exact .inr (.inl h)
    · rcases hhp with h | h
      · exact rtMemT_not_stack hpre h
      · exact new_not_stack hpre (.inr h)
  · -- the round constants
    have hlen' : ProverAsm.Statement.Keccak.rcBytes.length = TranscriptTier.rcSize :=
      ProverAsm.Keccak.X64.Scalar.rcBytes_length
    have hx : InRange TranscriptTier.rcAddr TranscriptTier.rcSize (TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
      inRange_add_self (hlen' ▸ hi)
    have hrc' : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
        (TranscriptTier.rcAddr + BitVec.ofNat 64 i) := ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hx⟩
    exact hW _ (psRc_not_own hpre hrt (.inr hx)) (regionsRc_not_stack hpre hrc')
      (fun h => rc_not_regions hpre hx ⟨_, hps, InRange.of_off (m := 288) h (by decide) hnw3⟩)
      (fun h => psRc_not_heap hpre (.inr hx) (proof_heap hpre hprov h).1) (hk0 _ (regionsRc_mapped hpre hrc'))

/-- **A lane store's call of `do_reserve_and_handle`** (`ln → rv`), with `c` scalars waiting: the
root of tree `t` stored at lane `4 c` (`ln_stored`), the call (`ReserveSpec`) stops, or regrows the
proof's block to at least 24 bytes more than its length and returns to `Rv` with `PV`. -/
theorem ln_rv (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hres : TranscriptTier.ReserveSpec rt Sr)
    {A Rv : Cut2} (hAs : Std A) (hRs : Std Rv) (hA0 : A.rs[own 0]? = some (3, 288)) (hAl : A.rs.length = 26)
    (hAd : A.dirty.tail = [(24, 0, 1)]) (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) (hAb : A.born = [8, 9])
    (hR0 : Rv.rs[own 0]? = some (3, 288)) (hRl : Rv.rs.length = 26) (hRt : ∀ g, (Rv.regions g)[24]? = some (g taskG, 1))
    (hRd : (24, 0, 1) ∈ Rv.dirty) (hRa : Rv.aliases.tail = psA) (hRb : Rv.bounds.drop 17 = [])
    {L : (Nat → BitVec 64) → Prop} {x : E} {xg : Nat} (hxl : ∀ g, L g → XLanes x xg g)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell sc a L x (.send x kr) sp bytes h g d)
      g st)
    {c : Nat} (hc : (g 144).toNat = c) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call TranscriptTier.reserveSym Rv.i))
    (hst : StoredAt Sy xg c) (hw : writesWithin Sy lnLim = true)
    (hok : callOk2 [] [] [] A Rv 26 Sy lims reserveLim [] = true) (hcall : LnCall Sy) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) Rv
      (fun g d => Base m0 g d ∧ PV rt S σ0 m0 T pool wp cell sc a L x kr sp bytes g d)
      (gC [] [] [] (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hb := hA.p.1
  obtain ⟨hpr, hla0, -, -, -⟩ := hA.p.2
  have hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 25 ≤ r := fun r hr => by
    rw [hAb] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
  have hfx := hA.fixed
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw3 : NoWrap (reg m0 .rdx) 288 := (region_ok hpre hps).1
  have hnw3' : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := hnw3
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hb.loc
  have hreg0 : (A.envAt k g st.data).regions[own 0]? = some (g 3, 288) := regions_some hA0
  have hbase0 : (A.envAt k g st.data).base (own 0) = reg m0 .rdx := (Env.base_eq hreg0).trans h3
  /- the leaf: the stack and the sponge, the root stored -/
  have hso1 := hm.sameOutside_within hA.wf hw
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hR := lnLim_scratch (k := k) hpre hS hAs hA0 hfx hb
  have hb1 : Base m0 g st1.data := Base.next (fun _ _ => rfl) hb (hm.df.trans hb.df)
  have hpr1 := PR.frame hpre hpr hb1 (fun _ _ => rfl) hso1 hk1 (fun y h => (hR y h).imp_right (sponge_arg hpre))
    (psHdr_not hpre hR) hpr.rest fun σ' hp => PsAt.frame hpre hp hso1 hk1 hR (ln_stored hA0 hxl hA hc hm hst)
  have hpa1 := hpr1.proofApart
  obtain ⟨σ, hrt, hlive, hpool, hcl, ⟨pv, hP, hprov, hrc⟩, hly, -⟩ := hpr1.rt
  have hpf := hP.2.1
  have hla : LiveApart σ st1.data.dmem := hrt.2.1.1
  have hdj := hP.2.2.2.2.2.2
  obtain ⟨σa, -, -, -, -, ⟨pva, ⟨-, hpfa, -⟩, -⟩, -⟩ := hpr.rt
  obtain ⟨-, -, ll⟩ := ps_loads (B := A) (g0 := g) (d := st.data) hbase0 hpfa.1
  /- the registers at the call -/
  obtain ⟨crdi, crsi, crdx, crsp⟩ := hcall
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm crsp
  have hrdi : reg st1.data .rdi = reg m0 .rdx + BitVec.ofNat 64 240 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ crdi]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (A.envAt k g st.data).vars 3 = g 3 from rfl, h3]
  have hlen := hpf.1.2.2.2
  have hlenN : (a.ps.proof ++ bytes).length < 2 ^ 64 := Nat.lt_of_le_of_lt hlen pv.cap.isLt
  have hrsi : (reg st1.data .rsi).toNat = (a.ps.proof ++ bytes).length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ crsi]
    show ((A.envAt k g st.data).load (own 0) 256 8).toNat = _
    rw [ll, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenN]
  have hrdx : (reg st1.data .rdx).toNat = 24 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ crdx]
    rfl
  have hstk : ∀ y, scratch st1.data Sr y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSr hb.loc hr (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  /- the `ProverState`'s bytes, the proof's header among them -/
  have hhdr : ∀ y, InRange (reg m0 .rdx + BitVec.ofNat 64 240) 16 y → InRange (reg m0 .rdx) 288 y :=
    fun y hy => InRange.of_off hy (by decide) hnw3
  have hpsN : ∀ y, InRange (reg m0 .rdx) 288 y → ¬σ.own y ∧ ¬scratchRet m0 S y ∧
      (st1.data.dmem.get? y).isSome ∧ ¬(RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y) ∧
      ¬InRegions (pv.block 1) y := fun y hy =>
    ⟨psRc_not_own hpre hrt (.inl hy), regions_not_stack hpre ⟨_, hps, hy⟩,
      hk0 _ (regionsRc_mapped hpre ⟨_, List.mem_append_left _ hps, hy⟩), psRc_not_heap hpre (.inl hy),
      fun ⟨c0, hc0, hyc⟩ => not_both hnw3 (hdj.1 c0 (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ hc0)))) (Disjoint.head_apart hdj c0 (List.mem_append_left _ (List.mem_append_left _ hc0)))
        hy hyc⟩
  have hold : ∀ y, InRegions (pv.block 1) y → (RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y) ∧
      ¬scratchRet m0 S y := fun y hy => proof_heap hpre hprov hy
  /- a block of the call's, live: apart from the proof's old block, kept live -/
  have hcbOld : ∀ b, CallBlk T sc a g st1.data b → b ∈ σ.live → ∀ y, InRange b.1 b.2 y →
      ¬InRegions (pv.block 1) y := fun b hb hl y hy ⟨c0, hc0, hyc⟩ =>
    not_both (hpf.2.1 c0 hc0).2.2 (hla.2.2 b hl).2.1 (ProofApart.apart hpa1 hla hpf.1 hpf.2.1 hb hl c0 hc0) hyc hy
  have hcbNot : ∀ b, CallBlk T sc a g st1.data b → b ∉ pv.block 1 := fun b hb hin =>
    hpa1 pv hpf.1.1 hpf.1.2.1 b hin hb
  /- `do_reserve_and_handle`'s precondition -/
  have hblk1 : ∀ c0 ∈ pv.block 1, 0 < c0.2 := fun c0 hc0 => (block_pos (by decide) hc0).2
  have hstkR : ∀ y, InRange (TranscriptTier.stackRegion st1.data Sr).1 (TranscriptTier.stackRegion st1.data Sr).2 y → scratchRet m0 S y :=
    fun y hy => (callee_stack hpre hSr hb.loc hr hy).1
  have hnwS : NoWrap (TranscriptTier.stackRegion st1.data Sr).1 (TranscriptTier.stackRegion st1.data Sr).2 := by
    unfold NoWrap TranscriptTier.stackRegion
    have h8 : (g 24 - 8#64).toNat = (g 24).toNat - 8 := toNat_sub_ofNat (by omega)
    rw [hr, toNat_sub_ofNat (x := g 24 - 8#64) (n := Sr) (by rw [h8]; omega), h8]
    dsimp only
    omega
  have hPc : ReservePreFor 1 1 false rt Sr σ pv st1.data := by
    refine ⟨hm.df.trans hb.df, callee_rtPreM hpre hSr hb.loc hr hk0 hrt, ?_, by rw [hrsi]; exact hlen,
      hpf.2.1, (fun h => nomatch h), ?_, ?_, ?_⟩
    · show RawVecAt _ (reg st1.data .rdi) _
      rw [hrdi]
      exact ⟨hpf.1.1, hpf.1.2.1⟩
    · show TranscriptTier.Disjoint ((reg st1.data .rdi, 16) :: TranscriptTier.stackRegion st1.data Sr :: pv.block 1)
      rw [hrdi]
      have hnwH : NoWrap (reg m0 .rdx + BitVec.ofNat 64 240) 16 := by
        unfold NoWrap
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      refine Disjoint.cons hnwH (fun r hr => ?_) (Disjoint.cons hnwS (fun c0 hc0 => ?_)
        ⟨fun c0 hc0 => (hpf.2.1 c0 hc0).2.2, ?_⟩)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact LayoutTables.apart_of_sep (Q := fun y => InRange (reg m0 .rdx) 288 y) (by show 0 < 16; decide) (by show 0 < Sr + 8; omega)
            (fun i hi => hhdr _ (inRange_add_self hi)) fun i hi hq => (hpsN _ hq).2.1 (hstkR _ (inRange_add_self hi))
        · exact LayoutTables.apart_of_sep (Q := fun y => InRange (reg m0 .rdx) 288 y) (by show 0 < 16; decide) (hblk1 r hr)
            (fun i hi => hhdr _ (inRange_add_self hi)) fun i hi hq => (hpsN _ hq).2.2.2.2 ⟨r, hr, inRange_add_self hi⟩
      · exact LayoutTables.apart_of_sep (Q := scratchRet m0 S) (by show 0 < Sr + 8; omega) (hblk1 c0 hc0)
          (fun i hi => hstkR _ (inRange_add_self hi)) fun i hi => (hold _ ⟨c0, hc0, inRange_add_self hi⟩).2
      · unfold TranscriptTier.VecHdr.block
        split <;> simp
    · rintro y ⟨r, hr, hy⟩
      obtain rfl := List.mem_singleton.mp hr
      change InRange (reg st1.data .rdi) 16 y at hy
      rw [hrdi] at hy
      exact (hpsN _ (hhdr _ hy)).1
    · intro l hl i hi hin
      change InRange (reg st1.data .rdi) 16 _ at hin
      rw [hrdi] at hin
      exact (region_ok hpre hps).2 l hl i hi (hhdr _ hin)
  /- the writes of the leaf and the call: the stack, the `ProverState`, the proof's header -/
  have hown0 : ∀ y, InLim (A.envAt k g st.data) [(own 0, 0, 288)] y → InRegions (a.regions m0) y := by
    intro y ⟨q, hq, b, sz, hrb, h1, h2⟩
    obtain rfl := List.mem_singleton.mp hq
    rw [hreg0] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    rw [h3] at h1 h2
    exact ⟨_, hps, (inRange_iff hnw3').mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
  have hres1 : ∀ y, InLim (A.envAt k g st.data) reserveLim y → InRegions (a.regions m0) y := by
    intro y ⟨q, hq, b, sz, hrb, h1, h2⟩
    obtain rfl := List.mem_singleton.mp hq
    exact hown0 y ⟨_, List.mem_singleton_self _, b, sz, hrb, by simp only at h1 ⊢; omega, by simp only at h2 ⊢; omega⟩
  refine Eventually.mono (pcallS hpre hS hAs hRs hA hm hpc (fun m hm' => hres σ pv m hm') hPc
    (σ := []) (res := []) (p := 26) (lim := lims) (clim := reserveLim) hok (by decide) (by decide) ?_
    (Rc := fun x => RtFoot σ Sr st1.data x ∨ InRegions (pv.block 1) x)
    (Q' := PV rt S σ0 m0 T pool wp cell sc a L x kr sp bytes) ?_) fun _ h => h
  · -- the leaf's and the callee's ranges
    intro q hq
    simp only [hAd, lims, reserveLim, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h st2 => .inl (task_dirty (hAt g) (hRt _) hRd rfl h)
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr fun x h st2 => .inr (.inr (hown0 x h))
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := A) hrb) (by rw [hAl]; decide)
    · exact .inr fun x h st2 => .inr (.inr (hres1 x h))
  intro st2 hq
  obtain ⟨σ', pv', hpost, hraw, hroom, -, -, hbl2, hby2, hlive2, hmoved, hvno, -, -, hdf2⟩ := hq
  rw [hrdi] at hraw hvno
  rw [hrsi, hrdx] at hroom
  rw [hrsi] at hby2
  have hso2 := hpost.2.2.2.1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  have hla' : LiveApart σ' st2.data.dmem := hpost.2.2.1
  have hswap : TranscriptTier.LiveSwap σ σ' (pv.block 1) (pv'.block 1) := liveSwap_of_grown hla.2.1 hlive2
  /- the bytes the call keeps -/
  have hWn : ∀ y, ¬σ.own y → ¬scratchRet m0 S y → ¬InRange (reg m0 .rdx + BitVec.ofNat 64 240) 16 y →
      ¬InRegions (pv.block 1) y → (st1.data.dmem.get? y).isSome →
      ¬(σ.own y ∨ scratch st1.data Sr y ∨ (InRange (reg st1.data .rdi) 16 y ∨ InRegions (pv.block 1) y) ∨
        (st1.data.dmem.get? y).isNone) := by
    intro y h1 h2 h3' h4 h5 hy
    rcases hy with hy | hy | (hy | hy) | hy
    · exact h1 hy
    · exact h2 (hstk _ hy)
    · exact h3' (hrdi ▸ hy)
    · exact h4 hy
    · rw [Option.isNone_iff_eq_none.mp hy] at h5
      cases h5
  /- the call's effect -/
  have hGc : ∀ x, (InRange (reg st1.data .rdi) 16 x ∨ InRegions (pv.block 1) x) →
      InLim (A.envAt k g st.data) reserveLim x ∨ InRegions (pv.block 1) x := by
    intro x hx
    rcases hx with hx | hx
    · rw [hrdi] at hx
      refine .inl ?_
      obtain ⟨q, hq, h⟩ := inLim_range (lo := 240) (hi := 256) hreg0 (by rw [h3]; omega)
        (by rw [h3]; exact hx) (by decide)
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨_, List.mem_singleton_self _, h⟩
    · exact .inr hx
  have hG'c : ∀ x, (InRange (reg st1.data .rdi) 16 x ∨ InRegions (pv.block 1) x) → σ'.own x →
      RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x := by
    intro x hx ho
    rcases hx with hx | hx
    · rw [hrdi] at hx
      exact absurd ho (hvno x ⟨_, List.mem_singleton_self _, hx⟩)
    · exact (hold x hx).1
  have hapc : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬(RtFoot σ Sr st1.data (b + BitVec.ofNat 64 i) ∨ InRegions (pv.block 1) (b + BitVec.ofNat 64 i)) := by
    intro r b n hbr i hi hx
    rcases hx with hx | hx
    · refine BL.rt_apart hpre hS hSr hAs hAborn (hAt g) hA hpr.task hk1 hr hrt (fun r hr25 b n hbr i hi => ?_) r b n hbr
        i hi hx
      have hr26 : r < 26 := hAl ▸ regions_lt (B := A) hbr
      obtain rfl : r = 25 := by omega
      rw [show (25 : Nat) = own 0 from rfl, hreg0] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      rw [h3]
      obtain ⟨n1, n2, n3, -, -⟩ := hpsN _ (inRange_add_self hi)
      refine ⟨fun h => ?_, n2⟩
      rcases h with h | h | h
      · exact n1 h
      · exact n2 (hstk _ h)
      · rw [Option.isNone_iff_eq_none.mp h] at n3
        cases n3
    · rcases Nat.lt_or_ge r 25 with hr25 | hr25
      · exact heap_apart hpre hS hAs hAborn (hAt g) hA hpr.task hr25 hbr hi (hold _ hx).1
      · have hr26 : r < 26 := hAl ▸ regions_lt (B := A) hbr
        obtain rfl : r = 25 := by omega
        rw [show (25 : Nat) = own 0 from rfl, hreg0] at hbr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
        rw [h3] at hx
        exact (hpsN _ (inRange_add_self hi)).2.2.2.2 hx
  /- the live blocks after it: the proof's block the old one, or handed out -/
  have hN : LiveStep σ0 m0 T sc.lines (freedB a) σ σ' := fun b hb =>
    ((hswap b).mp hb).imp And.left fun hnew x hx => by
      rcases hmoved with heq | hh
      · exact (hold x ⟨b, heq ▸ hnew, hx⟩).1
      · exact handed_from hrt hk0 (hh b hnew) (fun y hy => (hold y hy).1) hx
  obtain ⟨hce, hrt2⟩ := rt_callEffE (B := Rv) (p := 26) (g' := g) hpre hSr hA hm hr (List.Subset.refl _) hrt hpost
    (E := InRegions (pv.block 1)) (fun x hx => (hold x hx).1) hGc hG'c hN hapc
  /- the new block -/
  have hpsAt2 : PsAt S σ0 m0 T sc a σ' (reg m0 .rdx) (ProverAsm.Statement.Transcript.observed sp x) bytes
      st2.data := by
    refine PsAt.grown hpre hP hprov hrc hrt hk0 (W := fun y => σ.own y ∨ scratch st1.data Sr y ∨
      (InRange (reg st1.data .rdi) 16 y ∨ InRegions (pv.block 1) y) ∨ (st1.data.dmem.get? y).isNone)
      hso2 hk2 hWn hla' hswap hraw (by omega) hbl2 hby2 hmoved
  /- a block of the call's at `st2` was one at `st1` -/
  have hlay : ∀ t : Fin 3, ∀ j < (g (122 + 3 * t.val)).toNat, ∀ i < 16,
      ¬(σ.own (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i) ∨
        scratch st1.data Sr (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i) ∨
        (InRange (reg st1.data .rdi) 16 (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i) ∨
          InRegions (pv.block 1) (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i)) ∨
        (st1.data.dmem.get? (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i)).isNone) := by
    intro t j hj i hi
    obtain ⟨ls, ⟨hl, hc', hlv, hnew, -⟩, -⟩ := hly t
    have hi' : 24 * j + i < 24 * (g (120 + 3 * t.val)).toNat := by omega
    rw [off, addr_add]
    have hh := (hnew.2.2 _ hi').1.imp_right taken_freed
    exact hWn _ (hnew.2.2 _ hi').2 (rtMemT_not_stack hpre hh) (fun hy => (hpsN _ (hhdr _ hy)).2.2.2.1 hh)
      (hcbOld _ (.inl ⟨t, .inl rfl⟩) hlv _ (inRange_add_self hi')) (hnew.1 _ hi')
  have hcell : ∀ i < T, ∀ o, 8 ≤ o → o < 24 →
      ¬(σ.own (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) ∨
        scratch st1.data Sr (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) ∨
        (InRange (reg st1.data .rdi) 16 (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) ∨
          InRegions (pv.block 1) (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o)) ∨
        (st1.data.dmem.get? (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o)).isNone) := by
    intro i hi o _ ho
    have hf : PoolFoot T pool wp cell sc (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) :=
      .inr (.inr (.inr (.inr ⟨i, hi, .inl (inRange_add_self (Nat.lt_of_lt_of_le ho (by decide)))⟩)))
    obtain ⟨lines, hpr0, -⟩ := hpool
    exact hWn _ (((hpr0.1.2.2.2.1 i hi).2.2.2.1 _ (inRange_add_self (Nat.lt_of_lt_of_le ho (by decide)))).1)
      (fun h => PoolFoot.not_stack hpre h hf) (fun hy => PoolFoot.not_regions hpre ⟨_, hps, hhdr _ hy⟩ hf)
      (fun hy => heap_not_pool hpre (hold _ hy).1 hf) (hk0 _ (poolFoot_mapped hpre.2.2.2.1 hf))
  have hcb21 : ∀ b, CallBlk T sc a g st2.data b → CallBlk T sc a g st1.data b :=
    fun b hb => CallBlk.frame (fun _ _ => rfl) hso2 hlay hcell hb
  /- the proof's new block is none of the call's -/
  have hpa2 : ProofApart m0 T sc a g st2.data := by
    intro hv w0 w8 c0 hc0 hcb
    have hcap : hv.cap = pv'.cap := BitVec.eq_of_toNat_eq (w0.2.symm.trans hraw.1.2)
    have hptr : hv.ptr = pv'.ptr := BitVec.eq_of_toNat_eq (w8.2.symm.trans hraw.2.2)
    have e : hv.block 1 = pv'.block 1 := by unfold TranscriptTier.VecHdr.block; rw [hcap, hptr]
    rw [e] at hc0
    have hcb1 := hcb21 c0 hcb
    rcases hmoved with heq | hh
    · exact hcbNot c0 hcb1 (heq ▸ hc0)
    · have hpos := (block_pos (by decide) hc0).2
      have hl := CallBlk.live (fun t => (hly t).imp fun _ h => h.1) hcl hpool hcb1 hpos
      have hy := inRange_add_self (a := c0.1) hpos
      rcases ((hh c0 hc0).2.2 0 hpos).1 with h | h | h
      · exact hla.1 c0 hl 0 hpos h
      · have := (hla.2.2 c0 hl).1 0 hpos
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · exact hcbOld c0 hcb1 hl _ hy h
  /- the live blocks the call keeps -/
  have hkeep : ∀ b ∈ σ.live, b ∉ pv.block 1 → b ∈ σ'.live := fun b hb hn => (hswap b).mpr (.inl ⟨hb, hn⟩)
  refine ⟨hce, fresh2_none (by rw [hRl]), fun q hq => ?_, (fun q hq => by rw [hRb] at hq; cases hq), hdf2,
    ⟨⟨Base.next (fun _ _ => rfl) hb1 hdf2, hpr.D, hpr.D64, hpr.task, hpr.ones, hpr.rest, hpa2,
      hpr1.callApart.frame (fun _ _ => rfl) hso2 hlay hcell, σ', hrt2,
      fun b hb h1 h2 => hkeep b (hlive b hb h1 h2) fun hin => ?_, ?_, fun t => ?_, hpsAt2, fun t => ?_,
      trivial⟩,
      hla0, pv'.cap.toNat, hraw.1, by omega⟩⟩
  · -- the alias: `ps` the region's base
    rw [hRa] at hq
    simp only [psA, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show g 3 = (Rv.envAt k g st2.data).base (own 0) + BitVec.ofInt 64 0
    rw [Env.base_eq (show (Rv.envAt k g st2.data).regions[own 0]? = _ from regions_some hR0),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- a block live at the entry the call may not take is not the proof's old block
    have hpos := hblk1 b hin
    exact live0_not_freed hpre hb h1 h2 hpos (by
      rcases (hold _ ⟨b, hin, inRange_add_self hpos⟩).1 with (h | h | ⟨j, hj, h⟩) | ⟨r, hr, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (show InRegions _ _ from
          ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), h⟩))
      · exact .inr (.inr (show InRegions _ _ from ⟨r, List.mem_append_left _ hr, h⟩)))
  · -- the pool
    exact PoolNow.rtCall hpre hSr hb.loc hr hrt hpool hpost (F := fun b => b ∉ pv.block 1)
      (fun b hb hn => hkeep b hb hn)
      (fun lines hpr0 i hi h0 => hcbNot _ (.inr ⟨i, hi, (lines i).2, (lines i).1, (hpr0.1.2.2.2.1 i hi).1.2.1,
        (hpr0.1.2.2.2.1 i hi).1.2.2.1, h0, rfl⟩))
      (fun x hx hf => by
        rcases hx with hx | hx
        · rw [hrdi] at hx
          exact PoolFoot.not_regions hpre ⟨_, hps, hhdr _ hx⟩ hf
        · exact heap_not_pool hpre (hold _ hx).1 hf)
      (fun b _ ⟨q, hq, hm⟩ hin => poolMem_not_rtMem hpre hm (hold _ ⟨b, hin, hq⟩).1) hrt2
  · -- the clones
    refine (hcl t).keepF hk2 hso2 (fun hne hl i hi => ?_) (fun hne hl => hkeep _ hl (hcbNot _ (.inl ⟨t, .inr (.inr
      ⟨hne, rfl⟩)⟩))) hla'.1
    have hcb : CallBlk T sc a g st1.data (g (E.blkG t), 16 * (a.leaves t).ones.length) := .inl ⟨t, .inr (.inr ⟨hne, rfl⟩)⟩
    rcases hcl t with h | ⟨-, -, ⟨hmp, -, hbn⟩, -⟩
    · exact absurd h.1 hne
    have hx : RtMem σ0 T sc.lines m0.dmem (g (E.blkG t) + BitVec.ofNat 64 i) :=
      (hbn i hi).1.elim .inl fun h => .inr (.inl h)
    exact hWn _ (hla.1 _ hl i hi) (rtMem_not_stack hpre hx) (fun hy => (hpsN _ (hhdr _ hy)).2.2.2.1 (.inl hx))
      (hcbOld _ hcb hl _ (inRange_add_self hi)) (hmp i hi)
  · -- the layers
    obtain ⟨ls, hl, hof⟩ := hly t
    refine ⟨ls, LayersAt.rtCallF hpre hSr hb.loc hr hl hla hpost (F := fun b => b ∉ pv.block 1)
      (fun b hb => hcbNot b (.inl ⟨t, hb.imp_right .inl⟩)) (fun b hb hn => hkeep b hb hn)
      (fun x hx hh b hb hn hxb => ?_), hof⟩
    rcases hx with hx | hx
    · rw [hrdi] at hx
      exact (hpsN _ (hhdr _ hx)).2.2.2.1 hh
    · obtain ⟨c0, hc0, hxc⟩ := hx
      have hap := pairwise_mem hla.2.1 hb (hpf.2.1 c0 hc0).1 fun e => hn (e ▸ hc0)
      exact not_both (hla.2.2 b hb).2.1 (hpf.2.1 c0 hc0).2.2
        (hap.elim id ProverAsm.Commit.X64.Apart.symm) hxb hxc

/-- **`ln0 → rv0`**: with `c` scalars waiting (`ln0`'s walk `wkLn0 c`), the root of tree 0 stored,
`do_reserve_and_handle` stops or returns at `rv0` with room for its push. -/
theorem ln0_rv0 (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hres : TranscriptTier.ReserveSpec rt Sr)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) ln0
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell sc a (LanesAt a) (root a 0) (.send (root a 0) kr) sp bytes h g d)
      g st)
    {c : Nat} (hc : (g 144).toNat = c) (hm : Match (ln0.envAt k g st.data) (wkLn0 c).1 st1.data)
    (hpc : Stop.Ok (ln0.envAt k g st.data) k st1 (.call TranscriptTier.reserveSym rv0.i)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) rv0
      (fun g d => Base m0 g d ∧ PV rt S σ0 m0 T pool wp cell sc a (LanesAt a) (root a 0) kr sp bytes g d)
      (gC [] [] [] (ln0.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 :=
  have hok := okLn0 c (by have := hA.p.2.2.2.2.1; have := hA.p.2.2.2.2.2; omega)
  ln_rv hpre hS hSr hres ln_std cut2_std rfl rfl rfl ln_task rfl rfl rfl cut3_task (by decide) rfl
    (List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])) (fun _ h => h.xlanes 0) hA hc hm hpc hok.1.1 hok.1.2.2.1
    hok.1.2.2.2.2.1 hok.2

/-- **`ln2 → rv2`**: with `c` scalars waiting (`ln2`'s walk `wkLn2 c`), the root of tree 2 stored,
`do_reserve_and_handle` stops or returns at `rv2` with room for its push. -/
theorem ln2_rv2 (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hres : TranscriptTier.ReserveSpec rt Sr)
    {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {h : Sponge}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) ln2
      (fun g d => Base m0 g d ∧ PL rt S σ0 m0 T pool wp cell sc a (LanesAt a) (root a 2) (.send (root a 2) kr) sp bytes h g d)
      g st)
    {c : Nat} (hc : (g 144).toNat = c) (hm : Match (ln2.envAt k g st.data) (wkLn2 c).1 st1.data)
    (hpc : Stop.Ok (ln2.envAt k g st.data) k st1 (.call TranscriptTier.reserveSym rv2.i)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) rv2
      (fun g d => Base m0 g d ∧ PV rt S σ0 m0 T pool wp cell sc a (LanesAt a) (root a 2) kr sp bytes g d)
      (gC [] [] [] (ln2.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 :=
  have hok := okLn2 c (by have := hA.p.2.2.2.2.1; have := hA.p.2.2.2.2.2; omega)
  ln_rv hpre hS hSr hres ln_std cut2_std rfl rfl rfl ln_task rfl rfl rfl cut3_task (by decide) rfl
    (List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])) (fun _ h => h.xlanes 2) hA hc hm hpc hok.1.1 hok.1.2.2.1
    hok.1.2.2.2.2.1 hok.2

end

end

end ProverAsm.Bus.X64.Products.R
