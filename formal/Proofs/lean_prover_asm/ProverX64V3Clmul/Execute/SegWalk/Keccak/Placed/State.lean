module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.OpTrans
public import ProverX64V3Clmul.Execute.SegWalk.ErrStep

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the placed write's state, temporary blocks held

The placed write (6768 to 8143) holds up to three temporary heap blocks `T` across its calls: the
cells' `Vec<u32>`, the prior words' `Vec<Limbs>`, `place_value`'s result. `PAt` is the state
between its pieces: `MidL`'s, with its witnesses explicit, and the run from the handler's entry
also holding `T` (`OpStep`'s rows' blocks `rowBlocks ++ keccak_steps' block ++ T`), `T` live and
apart from what the handler and its callees write.

- `BlocksOff`: regions apart from the frame, the callees' stack, the machine's regions, its empty
  groups and `TABLE`, none of their bytes the runtime's; `BlocksOff.of_step` across a step of the
  machine, their bytes kept;
- `lanesStep_agree`: `keccak_steps`' step where memory agrees on its 24 bytes and its block;
- `PAt.of_step`: `PAt` across a step of the machine (a `put`, a `bump`, an `observe`), in
  `Arith.Mid.of_step`'s form.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff rows_of_step)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)

@[expose] public section

/-- **Regions off the handler's writes and the machine** in the runtime `σ`, the tables `h`, the
machine `s` and `TABLE` `tb`: apart from the frame, the callees' stack, the machine's regions, its
empty groups and `TABLE`, none of their bytes the runtime's. -/
structure BlocksOff [Kraken.Labels] (c : OpCtx) (σ : RtState) (h : SegHdrs) (s : SegMem GPow)
    (tb : Option GPowHdr) (bs : List Region) : Prop where
  frame : ∀ b ∈ bs, Apart b.1 b.2 (frameReg c.R).1 (frameReg c.R).2
  stack : ∀ b ∈ bs, Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)
  seg : ∀ b ∈ bs, ∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h c.gh s.mem.g, Apart b.1 b.2 r.1 r.2
  empty : ∀ b ∈ bs, ∀ e ∈ emptyCtrls h, Apart b.1 b.2 e 16
  table : OffTable tb bs
  notOwned : NotOwned σ bs

/-- **The placed write's state** at `m`: `MidL`'s with its witnesses (the runtime `σ1`, the tables
`h1`, `TABLE` `tb1`, `keccak_steps`' header `hk'`), the run from the entry holding the temporary
blocks `T` too; `keccak_steps`' 24 bytes, its block and `T` off the handler's writes and the
machine (`BlocksOff`); `T` live, apart from each other, from `keccak_steps` and the rows' blocks. -/
structure PAt [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (lanes : KeccakState) (σ1 : RtState) (h1 : SegHdrs) (s : SegMem GPow) (tb1 : Option GPowHdr)
    (hk' : VecHdr) (T : List Region) (m : MachineData) : Prop extends OpEnd c (fw c) m where
  step : OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
    (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ1 h1 s tb1
    (rowBlocks c.rs ++ hk'.block lanesBytes ++ T) c.m0 m
  rows : RowsAt σ1 m.dmem c.R s.seg c.rs
  on : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m
  frame : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1
  lookups : ∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]
  rowsOff : RowsOff c h1 s tb1
  lanes : LanesStep c.m0.dmem m.dmem la hk hk' ks (ks.push lanes)
  live : BlocksLive σ1 m.dmem (hk'.block lanesBytes ++ T)
  laMapped : Mapped m.dmem la 24 ∧ NoWrap la 24
  off : BlocksOff c σ1 h1 s tb1 ((la, 24) :: hk'.block lanesBytes ++ T)
  lanesRows : ∀ b ∈ hk'.block lanesBytes, ∀ r ∈ rowBlocks c.rs, Apart b.1 b.2 r.1 r.2
  tempsApart : ∀ b ∈ T, ∀ r ∈ (la, 24) :: hk'.block lanesBytes ++ rowBlocks c.rs,
    Apart b.1 b.2 r.1 r.2
  tempsDisj : Disjoint T
  tempsPos : ∀ b ∈ T, 0 < b.2
  /-- No read-only byte of the module lies in `T`. -/
  tempsRo : ∀ p, RoByte p → ¬ InRegions T p
  /-- The rows' and `keccak_steps`' blocks at the entry, live then. -/
  rbLive : ∀ b ∈ rowBlocks c.rs ++ hk.block lanesBytes, b ∈ c.σ.live
  entry : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks
  own : s.seg.own = c.s.seg.own
  ranges : SegMem.SameRanges c.s s
  /-- The entry's own cells lie in the pages (`Side.ownPaged`). -/
  ownPaged : ∀ t, c.s.own t = true → t < pageCells * c.n
  rowsEq : s.seg.rows = c.s.seg.rows
  align : c.R.toNat % 16 = 0
  segW : WordAt m.dmem c.R 8 c.sa.toNat
  /-- The rows' bytes are the entry's (`MidL.rowsKept`). -/
  rowsKept : ∀ p, InRegions (rowBlocks c.rs) p → m.dmem.get? p = c.m0.dmem.get? p

end

/-! ## `keccak_steps` where memory agrees -/

public section

/-- `keccak_steps`' block is not empty. -/
theorem lanes_pos {hk : VecHdr} {b : Region} (hb : b ∈ hk.block lanesBytes) : 0 < b.2 := by
  unfold VecHdr.block at hb
  split at hb
  · cases hb
  · rw [List.mem_singleton.1 hb]
    rename_i h
    have : hk.cap.toNat ≠ 0 := fun h' ↦ h (BitVec.eq_of_toNat_eq (by simpa using h'))
    show 0 < lanesBytes * hk.cap.toNat
    unfold lanesBytes
    omega

/-- **`keccak_steps`' step where memory agrees** on its 24 bytes and its block after. -/
theorem lanesStep_agree {d d1 d2 : DataMem} {la : BitVec 64} {hk hk' : VecHdr}
    {ks ks' : Array KeccakState} (h : LanesStep d d1 la hk hk' ks ks')
    (hag : ∀ p, InRange la 24 p ∨ InRegions (hk'.block lanesBytes) p →
      d2.get? p = d1.get? p) :
    LanesStep d d2 la hk hk' ks ks' := by
  rcases h with ⟨rfl, rfl, hk0⟩ | ⟨lanes, rfl, hv, hcap, hw, hpre⟩
  · exact .inl ⟨rfl, rfl, fun p hp ↦ (hag p hp).trans (hk0 p hp)⟩
  · have hsz : ks.size + 1 ≤ hk'.cap.toNat := by
      have := hv.2.2.2
      simpa using this
    have hne : hk'.cap ≠ 0 := fun h0 ↦ by rw [h0] at hsz; simp at hsz
    have hblk : ∀ i < lanesBytes * hk'.cap.toNat, InRegions (hk'.block lanesBytes)
        (hk'.ptr + BitVec.ofNat 64 i) := fun i hi ↦
      ⟨(hk'.ptr, lanesBytes * hk'.cap.toNat), by
        simp only [VecHdr.block, hne, ↓reduceIte, List.mem_singleton], inRange_off0 hi⟩
    have hla : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, InRange la 24 (a + BitVec.ofNat 64 i)) →
        WordAt d1 a n v → WordAt d2 a n v := fun hin hw ↦
      hw.of_agree fun i hi ↦ hag _ (.inl (hin i hi))
    have hlaO : ∀ o i, o + i < 24 → InRange la 24 (la + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun o i h ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_off0 h
    refine .inr ⟨lanes, rfl, ⟨?_, ?_, ?_, hv.2.2.2⟩, hcap, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact hla (fun i hi ↦ inRange_off0 (by omega)) hv.1
    · exact hla (fun i hi ↦ hlaO 8 i (by omega)) hv.2.1
    · exact hla (fun i hi ↦ hlaO 16 i (by omega)) hv.2.2.1
    · refine (hw i hi).of_agree fun j hj ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine hag _ (.inr (hblk _ ?_))
      have : lanesBytes * (ks.size + 1) ≤ lanesBytes * hk'.cap.toNat := Nat.mul_le_mul_left _ hsz
      unfold lanesBytes at this ⊢
      omega
    · refine (hag _ (.inr (hblk i ?_))).trans (hpre i hi)
      have : lanesBytes * (ks.size + 1) ≤ lanesBytes * hk'.cap.toNat := Nat.mul_le_mul_left _ hsz
      unfold lanesBytes at this hi ⊢
      omega

end

/-! ## Across a step of the machine -/

public section

variable [Kraken.Labels] {c : OpCtx} {S : Nat} {σ1 σ2 : RtState} {h1 h2 : SegHdrs}
  {s s' : SegMem GPow} {tb1 tb2 : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}

/-- **Regions off the machine across a step of it**: the regions, mapped, not wrapping, not empty,
none of their bytes in the step's own writes `W`: off the machine after it, their bytes kept. -/
theorem BlocksOff.of_step {bs : List Region}
    (hs : SegStep c.rt S σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s' tb2 m m')
    (H : SegHeld σ1 m.dmem c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1)
    (B : BlocksOff c σ1 h1 s tb1 bs)
    (hb : ∀ b ∈ bs, Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2)
    (hW : ∀ b ∈ bs, ∀ p, InRange b.1 b.2 p → ¬ W p) :
    BlocksOff c σ2 h2 s' tb2 bs ∧
      ∀ b ∈ bs, ∀ p, InRange b.1 b.2 p → m'.dmem.get? p = m.dmem.get? p := by
  have hnwB : ∀ q ∈ h1.blocks, NoWrap q.1 q.2 := fun q hq ↦ H.disj.1 q (mem_segRegions hq)
  have hnwTb : ∀ x, tb1 = some x → ∀ q ∈ x.blocks babyTable, NoWrap q.1 q.2 := fun x hx q hq ↦ by
    have ht := H.table
    rw [hx] at ht
    exact ht.2.2.2.2.2.2.2.2.1.1 q (List.mem_cons_of_mem _ hq)
  have solid : ∀ b ∈ bs, Solid σ1 m.dmem h1.blocks b := fun b hb' ↦
    ⟨(hb b hb').2.1, (hb b hb').2.2,
      fun p hp ↦ ⟨B.notOwned p ⟨b, hb', hp⟩, mapped_byte (hb b hb').1 hp⟩,
      fun q hq ↦ B.seg b hb' q (mem_segRegions hq)⟩
  have fresh : ∀ {G : BitVec 64 → Prop} {q : Region}, (∀ p, G p → InRegions h1.blocks p) →
      Handed S σ1 σ2 G m m' q.1 q.2 → FreshIn σ1 m.dmem h1.blocks q := fun hG hd p hp ↦ by
    rcases (handed_byte hd hp).1 with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))
  have kept : ∀ b ∈ bs, ∀ p, InRange b.1 b.2 p → m'.dmem.get? p = m.dmem.get? p :=
    fun b hb' p hp ↦ hs.byte_kept H (mapped_byte (hb b hb').1 hp) (B.notOwned p ⟨b, hb', hp⟩)
      (fun r hr hpr ↦ not_inRange_of_apart' (hb b hb').2.1 (H.disj.1 r hr) (B.seg b hb' r hr) hp
        hpr)
      (not_inRange_of_apart' (hb b hb').2.1 H.table.2.1 (B.table b hb').1 hp)
      (fun x hx ⟨q, hq, hpq⟩ ↦ not_inRange_of_apart' (hb b hb').2.1 (hnwTb x hx q hq)
        ((B.table b hb').2 x hx q hq) hp hpq)
      (hW b hb' p hp)
  refine ⟨⟨B.frame, B.stack, fun b hb' r hr ↦ ?_, fun b hb' e he ↦ B.empty b hb' e (hs.empty e he),
    fun b hb' ↦ ⟨(B.table b hb').1, fun x hx q hq ↦ ?_⟩, fun p ⟨b, hb', hp⟩ ho ↦ ?_⟩, kept⟩
  · rw [hs.g] at hr
    by_cases hq : r ∈ h2.blocks
    · rcases hs.handed r hq with h0 | hd
      · exact B.seg b hb' r (mem_segRegions h0)
      · exact (solid b hb').apart_fresh hnwB hd.2.1 (hs.held.pos r hq) (fresh (fun _ h ↦ h) hd)
    · refine B.seg b hb' r ?_
      simp only [segRegions, List.mem_cons, List.mem_append] at hr ⊢
      tauto
  · cases htb0 : tb1 with
    | some x0 =>
      have e : tb2 = tb1 := hs.table (by simp [htb0])
      rw [e] at hx
      exact (B.table b hb').2 x hx q hq
    | none =>
      have hqn : q ∈ tableNew tb1 tb2 := by rw [htb0, hx]; exact hq
      have hd := hs.tableHanded q hqn
      have hTB := hs.held.table
      rw [hx] at hTB
      exact (solid b hb').apart_fresh hnwB hd.2.1 (tableBlocks_pos hTB.2.2.2.2.2.1 q hq)
        (fresh (fun _ h ↦ h) hd)
  · rcases hs.own ho with h | h | h
    · exact B.notOwned p ⟨b, hb', hp⟩ h
    · exact not_isNone_of_isSome (mapped_byte (hb b hb').1 hp) h
    · obtain ⟨q, hq, hpq⟩ := h
      exact not_inRange_of_apart' (hb b hb').2.1 (hnwB q hq)
        (B.seg b hb' q (mem_segRegions hq)) hp hpq

end

/-! ## `PAt` across a step of the machine -/

public section

variable [Host] {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 σ2 : RtState} {h1 h2 : SegHdrs}
  {s s' : SegMem GPow} {tb1 tb2 : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}

/-- The regions `PAt` keeps off the machine: `keccak_steps`' 24 bytes, its block, `T`. -/
theorem PAt.mapped (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) :
    ∀ b ∈ (la, 24) :: hk'.block lanesBytes ++ T, Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2 := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨M.laMapped.1, M.laMapped.2, show 0 < 24 by decide⟩
    · have hl := M.live b (List.mem_append_left _ hb)
      exact ⟨hl.2.1, hl.2.2, lanes_pos hb⟩
  · have hl := M.live b (List.mem_append_right _ hb)
    exact ⟨hl.2.1, hl.2.2, M.tempsPos b hb⟩

omit [Host] in
/-- The callees' stack from the handler's entry, `c.S + 8` bytes and the return slot, is
`R - 8 - S`'s `S + 16` bytes. -/
theorem stack_eq (hR0 : rspOf c.m0 = c.R) :
    rspOf c.m0 - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
  rw [hR0, BitVec.ofNat_add]
  ring

/-- **A byte of the regions `PAt` keeps is not one a step of the handler writes** (`c.W`): the
callees' stack or the frame. -/
theorem PAt.not_W (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m)
    {b : Region} (hb : b ∈ (la, 24) :: hk'.block lanesBytes ++ T) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ c.W p := by
  have hnw := (M.mapped b hb).2.1
  have hstk : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap M.on.rt.1
    rwa [M.rsp, ← M.entry.1] at this
  rintro (h | h)
  · refine not_inRange_of_apart' hnw hstk ?_ hp h
    rw [stack_eq M.entry.1]
    exact M.off.stack b hb
  · exact not_inRange_of_apart' hnw M.frame.noWrap (M.off.frame b hb) hp h

/-- **The placed write's state across a step of the machine** (a `put`, a `bump`, an `observe`):
`PAt` at `m`, a step of the machine from `m` to `m'` whose own writes `W` are the callees' stack
or frame bytes off the rows' area, none read-only; the model's step keeping the segment's own
ranges and the rows' counts; RSP `R`, the direction flag clear, R15, the frame's bytes outside
`fw` and the segment's word kept: `PAt` at `m'`, the step's witnesses. -/
theorem PAt.of_step (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m)
    (hs : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s' tb2 m m')
    (hW : ∀ p, W p → scratchRet c.m0 (c.S + 8) p ∨
      (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ rowsArea c.R p))
    (hWro : ∀ p, W p → ¬ RoByte p)
    (hown : s'.seg.own = s.seg.own) (hrg : SegMem.SameRanges s s') (hrows : s'.seg.rows = s.seg.rows)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    (hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      m'.dmem.get? p = m.dmem.get? p)
    (hsegW : WordAt m'.dmem c.R 8 c.sa.toNat) :
    PAt c la hk ks lanes σ2 h2 s' tb2 hk' T m' := by
  obtain ⟨hR0, hla0, hbl0⟩ := M.entry
  have hrspm : rspOf m = c.R := M.rsp
  have hWc : ∀ p, W p → c.W p := fun p hp ↦ (hW p hp).imp id And.left
  obtain ⟨B', hkept⟩ := BlocksOff.of_step hs M.on.held M.off M.mapped
    fun b hb p hp hw ↦ M.not_W hb hp (hWc p hw)
  -- The rows' blocks and area miss `W`.
  have hstkNW : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap M.on.rt.1
    rwa [hrspm, ← hR0] at this
  have hW' : ∀ p, W p → ¬ rowsArea c.R p ∧ ¬ InRegions (rowBlocks c.rs) p := fun p hp ↦ by
    rcases hW p hp with h | ⟨h, hna⟩
    · refine ⟨fun ha ↦ ?_, fun ⟨b, hb, hpb⟩ ↦ not_inRange_of_apart'
        (M.rows.live b hb).2.2 hstkNW (by rw [stack_eq hR0]; exact M.rowsOff.stack b hb) hpb h⟩
      have hS := M.on.rt.1.1
      rw [hrspm] at hS
      have e1 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := by
        rw [hR0]; exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
      have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hstkNW).1 h
      rw [e1] at h1
      have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := M.frame.noWrap
      have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      unfold NoWrap frameReg frameRegBytes at hnwF
      dsimp only at hnwF
      rw [e8] at hnwF
      have e2 : (c.R + 1152#64).toNat = c.R.toNat + 1152 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega)).1 (rowsArea_wide ha)
      rw [e2] at h2
      omega
    · exact ⟨hna, fun ⟨b, hb, hpb⟩ ↦ not_inRange_of_apart'
        (M.rows.live b hb).2.2 M.frame.noWrap (M.rows.frame b hb) hpb h⟩
  obtain ⟨hra', hro'⟩ := rows_of_step hs M.on.held M.on.rt.2.2.1 M.frame M.rows M.rowsOff hrows hW'
  obtain ⟨hF', hlk'⟩ := FrameOk.of_step M.on M.frame M.lookups hs
  have hOn' : SegOn c.rt (c.S + 8) σ2 c.sa h2 s' c.pg c.pgt c.ga c.n c.gh tb2 m' :=
    SegOn.of_step M.on hs (by rw [hrsp, hrspm]) hdf hWro
  -- A block of `PAt`'s list, none of the machine's.
  have notH : ∀ b ∈ (la, 24) :: hk'.block lanesBytes ++ T, b ∉ h1.blocks := fun b hb hbh ↦ by
    have := apart_self_pos (M.off.seg b hb b (mem_segRegions hbh))
    have := (M.mapped b hb).2.2
    omega
  have hmemL : ∀ {b : Region}, b ∈ hk'.block lanesBytes ++ T →
      b ∈ (la, 24) :: hk'.block lanesBytes ++ T := fun hb ↦ by
    rcases List.mem_append.1 hb with hb | hb
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hb)
    · exact List.mem_append_right _ hb
  -- `PAt`'s regions stay data memory.
  have hmap : ∀ b ∈ (la, 24) :: hk'.block lanesBytes ++ T, Mapped m'.dmem b.1 b.2 := fun b hb i hi ↦ by
    rw [hkept b hb _ (inRange_off0 hi)]
    exact (M.mapped b hb).1 i hi
  have hst := OpStep.trans_seg hla0 hbl0 M.step hs M.own (hrspm.trans hR0.symm) M.rbLive
    (fun b hb ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 hb with hb | hb
        · refine ⟨(M.rows.live b hb).1, fun hbh ↦ ?_⟩
          have := apart_self_pos (M.rowsOff.seg b hb b (mem_segRegions hbh))
          have := rowBlocks_pos hb
          omega
        · exact ⟨(M.live b (List.mem_append_left _ hb)).1,
            notH b (List.mem_append_left _ (List.mem_cons_of_mem _ hb))⟩
      · exact ⟨(M.live b (List.mem_append_right _ hb)).1, notH b (List.mem_append_right _ hb)⟩)
    (fun b hb r hr ↦ by
      have hseg : r ∈ h2.blocks → r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h2 c.gh s'.mem.g :=
        mem_segRegions
      rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 hb with hb | hb
        · rcases List.mem_append.1 hr with hr | hr
          · exact hro'.seg b hb r (hseg hr)
          · obtain ⟨-, x, hx, hrx⟩ := mem_tableNew hr
            exact (hro'.table b hb).2 x hx r hrx
        · have hbL := hmemL (List.mem_append_left _ hb)
          rcases List.mem_append.1 hr with hr | hr
          · exact B'.seg b hbL r (hseg hr)
          · obtain ⟨-, x, hx, hrx⟩ := mem_tableNew hr
            exact (B'.table b hbL).2 x hx r hrx
      · have hbL := hmemL (List.mem_append_right _ hb)
        rcases List.mem_append.1 hr with hr | hr
        · exact B'.seg b hbL r (hseg hr)
        · obtain ⟨-, x, hx, hrx⟩ := mem_tableNew hr
          exact (B'.table b hbL).2 x hx r hrx)
  exact {
    rsp := hrsp
    df := hdf
    keep := fun p hp hfw ↦ (hkeep p hp hfw).trans (M.keep p hp hfw)
    r15 := hr15.trans M.r15
    step := hst.mono fun p hp ↦ hp.elim id fun h ↦ .inl (hWc p h)
    rows := hra'
    on := hOn'
    frame := hF'
    lookups := hlk'
    rowsOff := hro'
    lanes := lanesStep_agree M.lanes fun p hp ↦ by
      rcases hp with hp | ⟨b, hb, hpb⟩
      · exact hkept _ (List.mem_append_left _ List.mem_cons_self) p hp
      · exact hkept b (List.mem_append_left _ (List.mem_cons_of_mem _ hb)) p hpb
    live := fun b hb ↦ ⟨(hs.live b).2 (.inl ⟨(M.live b hb).1, notH b (hmemL hb)⟩), hmap b (hmemL hb), (M.live b hb).2.2⟩
    laMapped := ⟨hmap _ (List.mem_append_left _ List.mem_cons_self), M.laMapped.2⟩
    off := B'
    lanesRows := M.lanesRows
    tempsApart := M.tempsApart
    tempsDisj := M.tempsDisj
    tempsPos := M.tempsPos
    tempsRo := M.tempsRo
    rbLive := M.rbLive
    entry := M.entry
    own := hown.trans M.own
    ranges := M.ranges.trans hrg
    ownPaged := M.ownPaged
    rowsEq := hrows.trans M.rowsEq
    align := M.align
    segW := hsegW
    rowsKept := fun p hp ↦ (Arith.rowBytes_of_step hs M.on.held M.on.rt.2.2.1 M.rows M.rowsOff
      (fun p h ↦ (hW' p h).2) p hp).trans (M.rowsKept p hp) }

/-- **The bytes of the placed write's state are the run's.** -/
theorem PAt.under {ρ : RunCfg} {k : Nat} (hp : KOn ρ k c la) (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes)) (hrm : SegWalk.Room ρ s 1 1)
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) : Under ρ k (RowKit.pctx c σ1 h1 s tb1 m) := hp.later hR M.step M.ranges hrm

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed
