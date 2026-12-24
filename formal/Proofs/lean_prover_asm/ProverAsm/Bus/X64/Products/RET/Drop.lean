module

public import ProverAsm.Bus.X64.Products.RET.Step
public import ProverAsm.Bus.X64.Products.R.Reserve
public import ProverAsm.Bus.X64.Products.LayerVecs.Facts

/-!
# `gkr::prove_products_with`: `RET`'s drop of the layers

At `res` the leaf stores the result and calls `drop_glue::<[Vec<Vec<F192>>; 3]>` on the layers'
`Vec`s at `2624(%rsp)` (`DropVecsSpec` with `layerVecsHdrs`). The headers the glue reads are tree
`t`'s layers' (`off p (24 j)`, `j` below the length) and the tree's `Vec` itself (`2624 + 24 t`):
`layerVecsHdrs_eq`. Their blocks are the call's blocks of the keys `lvl t j` and `vec t`
(`dropKeys`, `blocks_eq`), each live, of heap bytes, the list without repeats (`CallApart`).

- `hdrOf`: the `Vec` header the glue reads at an address;
- `dropKeys`, `blkOf`: the blocks the glue frees, by key;
- `res_dg`: `res → dg`, `PRet` with all three clones still to free.
-/

namespace ProverAsm.Bus.X64.Products.R

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- The `Vec` header (capacity, pointer) the drop glue reads at `x`. -/
def hdrOf (d : DataMem) (x : BitVec 64) : TranscriptTier.VecHdr :=
  ⟨BitVec.ofNat 64 (wordOf d x 8), BitVec.ofNat 64 (wordOf d (off x 8) 8)⟩

/-- The keys of the blocks the glue frees, in its order: per tree its layers', then its `Vec`'s. -/
def dropKeys (len : Fin 3 → Nat) : List BlkKey :=
  (List.finRange 3).flatMap fun t => (List.range (len t)).map (BlkKey.lvl t) ++ [BlkKey.vec t]

/-- The block the glue frees for a key: the header's at the layer's or the tree's `Vec`'s address
(`L` the layers' `Vec`s, `ptr t` tree `t`'s pointer). -/
def blkOf (d : DataMem) (L : BitVec 64) (ptr : Fin 3 → BitVec 64) : BlkKey → List (BitVec 64 × Nat)
  | .vec t => (hdrOf d (off L (24 * t.val))).block 24
  | .lvl t j => (hdrOf d (off (ptr t) (24 * j))).block 24
  | _ => []

end

public section

section
variable {σ0 : RtState} {m0 : MachineData} {T : Nat} {sc : Scratches} {a : ProductsArgs}

theorem vecBlocks_map (hs : List (BitVec 64 × Nat)) (f : BitVec 64 × Nat → TranscriptTier.VecHdr) :
    vecBlocks hs (hs.map f) = hs.flatMap fun p => (f p).block p.2 := by
  induction hs with
  | nil => rfl
  | cons p hs ih => simp [vecBlocks, List.flatMap_cons] at ih ⊢; exact ih

/-- **The headers the glue reads**, its RDI `L`: per tree `t` its layers' (`off p (24 j)`, `j` below the
length) and its `Vec`'s, as the words at `L + 24 t` give the pointer and the length. -/
theorem layerVecsHdrs_eq {d : MachineData} {L : BitVec 64} (hL : reg d .rdi = L) {ptr : Fin 3 → BitVec 64}
    {len : Fin 3 → Nat} (hptr : ∀ t : Fin 3, UsizeAt d.dmem (off L (24 * t.val + 8)) (ptr t).toNat)
    (hlen : ∀ t : Fin 3, UsizeAt d.dmem (off L (24 * t.val + 16)) (len t)) :
    layerVecsHdrs d = (List.finRange 3).flatMap fun t =>
      ((List.range (len t)).map fun j => (off (ptr t) (24 * j), 24)) ++ [(off L (24 * t.val), 24)] := by
  have e : ∀ t : Fin 3, vecVecHdrs d.dmem (off L (24 * t.val)) 24 =
      ((List.range (len t)).map fun j => (off (ptr t) (24 * j), 24)) ++ [(off L (24 * t.val), 24)] := by
    intro t
    unfold vecVecHdrs recordHdrs
    rw [off_off, off_off, (wordAt_of_usizeAt (hptr t)).2,
      (wordAt_of_usizeAt (hlen t)).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    congr 1
    simp only [List.map_cons, List.map_nil, Nat.add_zero]
    induction len t with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.map_append, ih]; rfl
  unfold layerVecsHdrs
  rw [hL]
  have h3 : List.range 3 = (List.finRange 3).map (·.val) := by decide
  rw [h3, List.flatMap_map]
  exact congrArg (List.flatMap · (List.finRange 3)) (funext fun t => e t) |>.trans rfl

/-- **The blocks the glue frees**, by key (`dropKeys`, `blkOf`). -/
theorem blocks_eq {d : MachineData} {L : BitVec 64} (hL : reg d .rdi = L) {ptr : Fin 3 → BitVec 64}
    {len : Fin 3 → Nat} (hptr : ∀ t : Fin 3, UsizeAt d.dmem (off L (24 * t.val + 8)) (ptr t).toNat)
    (hlen : ∀ t : Fin 3, UsizeAt d.dmem (off L (24 * t.val + 16)) (len t)) :
    vecBlocks (layerVecsHdrs d) ((layerVecsHdrs d).map fun p => hdrOf d.dmem p.1) =
      (dropKeys len).flatMap (blkOf d.dmem L ptr) := by
  rw [vecBlocks_map, layerVecsHdrs_eq hL hptr hlen, dropKeys, List.flatMap_assoc, List.flatMap_assoc]
  congr 1
  funext t
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_map, List.flatMap_map]
  rfl

/-- A header from its two words. -/
theorem hdrOf_eq {d : DataMem} {x : BitVec 64} {cap : Nat} {p : BitVec 64} (h0 : UsizeAt d x cap)
    (h8 : UsizeAt d (off x 8) p.toNat) : hdrOf d x = ⟨BitVec.ofNat 64 cap, p⟩ := by
  unfold hdrOf
  rw [(wordAt_of_usizeAt h0).2, (wordAt_of_usizeAt h8).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A `Vec`'s block of 24-byte elements: none for capacity `0`, else `(p, 24 cap)`. -/
theorem block24 {cap : Nat} (hc : cap < 2 ^ 64) {p : BitVec 64} {b : BitVec 64 × Nat}
    (hb : b ∈ (⟨BitVec.ofNat 64 cap, p⟩ : TranscriptTier.VecHdr).block 24) : cap ≠ 0 ∧ b = (p, 24 * cap) := by
  unfold TranscriptTier.VecHdr.block at hb
  split at hb
  · cases hb
  · next h =>
    obtain rfl := List.mem_singleton.mp hb
    have e : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    refine ⟨fun h0 => h (by rw [h0]; rfl), by rw [e]⟩

/-- **A block the glue frees**, at the runtime's `σ` with tree `t`'s layers at ghosts `120 + 3 t` to
`122 + 3 t` (`LayersAt`) and their words at `L + 24 t`: the call's block of its key, live, each byte
memory a call may change at the entry or a `Leaves`' block's. -/
theorem blkOf_good {σ : RtState} {g : Nat → BitVec 64} {d : MachineData} {L : BitVec 64}
    (hly : ∀ t : Fin 3, ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g (120 + 3 * t.val)) (g (121 + 3 * t.val))
      (g (122 + 3 * t.val)) ls)
    (hcap : ∀ t : Fin 3, UsizeAt d.dmem (off L (24 * t.val)) (g (120 + 3 * t.val)).toNat)
    (hptr : ∀ t : Fin 3, UsizeAt d.dmem (off L (24 * t.val + 8)) (g (121 + 3 * t.val)).toNat)
    {k : BlkKey} (hk : k ∈ dropKeys fun t => (g (122 + 3 * t.val)).toNat) {b : BitVec 64 × Nat}
    (hb : b ∈ blkOf d.dmem L (fun t => g (121 + 3 * t.val)) k) :
    KeyBlk T sc a g d k b ∧ b ∈ σ.live ∧ 0 < b.2 ∧
      ∀ i < b.2, RtMem σ0 T sc.lines m0.dmem (b.1 + BitVec.ofNat 64 i) ∨ InRegions a.taken (b.1 + BitVec.ofNat 64 i) := by
  simp only [dropKeys, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hk
  obtain ⟨t, -, ⟨j, hj, rfl⟩ | rfl⟩ := hk
  · obtain ⟨ls, hlen, -, -, -, hl⟩ := hly t
    rw [hlen] at hj
    obtain ⟨cap, q, u0, u8, -, -, -, hblk⟩ := hl j hj
    simp only [blkOf] at hb
    rw [hdrOf_eq u0 (by rw [off_off] at u8 ⊢; exact u8)] at hb
    obtain ⟨hc0, rfl⟩ := block24 u0.1 hb
    rcases hblk with h0 | ⟨hlv, hn⟩
    · exact absurd h0 hc0
    refine ⟨⟨by rw [hlen]; exact hj, cap, q, u0, u8, rfl⟩, hlv, by simp only; omega, fun i hi => ?_⟩
    rcases hn with hn | hn
    · exact (hn.2.2 i hi).1
    · exact .inr ⟨_, hn, inRange_add_self hi⟩
  · obtain ⟨ls, hlen, hle, hlv, hn, -⟩ := hly t
    simp only [blkOf] at hb
    rw [hdrOf_eq (hcap t) (by rw [off_off]; exact hptr t), BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    have hb' : b ∈ (⟨BitVec.ofNat 64 (g (120 + 3 * t.val)).toNat, g (121 + 3 * t.val)⟩ :
        TranscriptTier.VecHdr).block 24 := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hb
    obtain ⟨hc0, rfl⟩ := block24 (g (120 + 3 * t.val)).isLt hb'
    exact ⟨rfl, hlv, by simp only; omega, fun i hi => (hn.2.2 i hi).1⟩

theorem dropKeys_nodup (len : Fin 3 → Nat) : (dropKeys len).Nodup := by
  unfold dropKeys
  refine List.nodup_flatMap.mpr ⟨fun t _ => ?_, (List.nodup_finRange 3).pairwise_of_forall_ne fun t _ t' _ hne => ?_⟩
  · refine List.nodup_append.mpr ⟨(List.nodup_range).map fun _ _ h => by cases h; rfl, List.nodup_singleton _,
      fun x hx y hy => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    obtain rfl := List.mem_singleton.mp hy
    exact BlkKey.noConfusion
  · intro x hx hx'
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hx'
    rcases hx with ⟨j, -, rfl⟩ | rfl <;> rcases hx' with ⟨j', -, h⟩ | h <;> cases h <;> exact hne rfl

/-- **The blocks the glue frees are distinct**: one per key (`CallApart`). -/
theorem drop_nodup {g : Nat → BitVec 64} {d : MachineData} (hca : CallApart T sc a g d) {L : BitVec 64}
    {len : Fin 3 → Nat} {ptr : Fin 3 → BitVec 64}
    (hgood : ∀ k ∈ dropKeys len, ∀ b ∈ blkOf d.dmem L ptr k, KeyBlk T sc a g d k b ∧ 0 < b.2) :
    ((dropKeys len).flatMap (blkOf d.dmem L ptr)).Nodup := by
  have hblk : ∀ k, (blkOf d.dmem L ptr k).Nodup := fun k => by
    cases k <;> simp only [blkOf, TranscriptTier.VecHdr.block] <;> (try split) <;> simp
  refine List.nodup_flatMap.mpr ⟨fun k _ => hblk k, (dropKeys_nodup len).pairwise_of_forall_ne
    fun k hk k' hk' hne b hb hb' => hne ?_⟩
  obtain ⟨h1, hpos⟩ := hgood k hk b hb
  exact hca k k' b h1 (hgood k' hk' b hb').1 hpos

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- An entry block of the `ProverState`'s among the arguments' regions. -/
theorem psHeap_mem {c : BitVec 64 × Nat} (hc : c ∈ a.ps.heap.blocks) : c ∈ a.regions m0 := by
  simp only [ProductsArgs.regions]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hc))

omit [Host] in
/-- A block of the `ProverState` with the proof's `Vec` `h`: the proof's, or one of the entry's. -/
theorem psBlk_cases {h : TranscriptTier.VecHdr} {c : BitVec 64 × Nat}
    (hc : c ∈ ({ a.ps.heap with proof := h } : TranscriptTier.PsHeap).blocks) :
    c ∈ h.block 1 ∨ c ∈ a.ps.heap.blocks := by
  simp only [TranscriptTier.PsHeap.blocks, List.mem_append] at hc ⊢
  rcases hc with (hc | hc) | hc
  · exact .inl hc
  · exact .inr (.inl (.inr hc))
  · exact .inr (.inr hc)

/-- **An entry block of the `ProverState`'s holds no byte of a `Leaves`' block**: the arguments' regions
are apart. -/
theorem psBlk_not_taken (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {c : BitVec 64 × Nat}
    (hc : c ∈ a.ps.heap.blocks) {x : BitVec 64} (hx : InRange c.1 c.2 x) : ¬InRegions a.taken x := by
  rintro ⟨r, hr, hxr⟩
  have hP := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).1).1).1
  simp only [ProductsArgs.regions] at hP
  have hcm : c ∈ [(reg m0 .rdi, productsBytes), (reg m0 .rsi, 3 * leavesBytes)] ++ a.ps.regions (reg m0 .rdx) :=
    List.mem_append_right _ (List.mem_cons_of_mem _ hc)
  have hcr : c ∈ a.regions m0 := by simp only [ProductsArgs.regions]; exact List.mem_append_left _ hcm
  have hrr : r ∈ a.regions m0 := by simp only [ProductsArgs.regions]; exact List.mem_append_right _ hr
  exact not_both (region_ok hpre hcr).1 (region_ok hpre hrr).1 ((List.pairwise_append.mp hP).2.2 c hcm r hr) hx hxr

/-- **The clones apart from what `RET` keeps** (`Sep` with all three still to free), from `PR`'s facts
at a cut from `res` on: the point's block none of the call's (`PointAt`), the proof's block none of
them (`ProofApart`), the `ProverState`'s entry blocks arguments' (the clones handed out during the
call), the call's blocks one per key (`CallApart`). -/
theorem sep0 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} {xs : List E}
    (hpa : ProofApart m0 T sc a g d) (hca : CallApart T sc a g d)
    (hcl : ∀ t : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t)) (a.leaves t).ones)
    (hpt : PointAt S σ0 m0 T sc a (g 150) (g 151) xs σ g d) : Sep m0 T sc a 0 g d := by
  have hcb : ∀ t : Fin 3, (a.leaves t).ones ≠ [] → CallBlk T sc a g d (cloneB a g t) :=
    fun t hn => .inl ⟨t, .inr (.inr ⟨hn, rfl⟩)⟩
  have hpos : ∀ t : Fin 3, (a.leaves t).ones ≠ [] → 0 < (cloneB a g t).2 := fun t hn => by
    have := List.length_pos_iff.mpr hn
    show 0 < 16 * _
    omega
  refine ⟨fun h0 t _ hn e => ?_, fun h w0 w8 c hc t _ hn e => ?_, fun j hj cap q w8 w16 hcap t _ hn e => ?_,
    fun t t' _ _ hn hn' e => ?_⟩
  · rcases hpt.2.2 with h | ⟨-, -, hnc, -⟩
    · exact h0 h
    · exact hnc (e ▸ hcb t hn)
  · rcases psBlk_cases hc with hc | hc
    · exact hpa h w0 w8 c hc (e ▸ hcb t hn)
    · subst e
      rcases hcl t with ⟨h0, -⟩ | ⟨-, -, ⟨hmp, -, hbn⟩, -⟩
      · exact hn h0
      have hx : InRegions (a.regions m0) (g (E.blkG t) + BitVec.ofNat 64 0) :=
        ⟨_, psHeap_mem hc, inRange_add_self (hpos t hn)⟩
      rcases (hbn 0 (hpos t hn)).1 with h | h
      · exact regions_not_own hpre hx h
      · have := regionsRc_mapped hpre (let ⟨r, hr, hxr⟩ := hx; ⟨r, List.mem_append_left _ hr, hxr⟩)
        unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  · exact absurd (hca (.line j) (.clone t) _ ⟨hj, cap, q, w8, w16, hcap, rfl⟩ (e ▸ ⟨hn, rfl⟩) (by
      simp only [lineBlock, lineBytes]; omega)) (by simp)
  · have := hca (.clone t) (.clone t') (cloneB a g t) ⟨hn, rfl⟩ ⟨hn', e⟩ (hpos t hn)
    cases this
    rfl

/-- **The result's bytes are none of the `ProverState`'s**: neither its 288 bytes nor its entry
blocks (the arguments' regions apart) nor a block handed out during the call. -/
theorem res_not_ps (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {c : BitVec 64 × Nat}
    (hc : c = (reg m0 .rdx, 288) ∨ c ∈ a.ps.heap.blocks) {x : BitVec 64} (hx : InRange c.1 c.2 x) :
    ¬InRange (reg m0 .rdi) 96 x := by
  intro hr
  have hP := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).1).1).1
  simp only [ProductsArgs.regions] at hP
  have hPa := (List.pairwise_append.mp (List.pairwise_append.mp hP).1).2.2
  have hcm : c ∈ a.ps.regions (reg m0 .rdx) := by
    rcases hc with rfl | hc
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ hc
  have hcr : c ∈ a.regions m0 := by
    simp only [ProductsArgs.regions]; exact List.mem_append_left _ (List.mem_append_right _ hcm)
  exact not_both (region_ok hpre res_mem).1 (region_ok hpre hcr).1
    (hPa _ (List.mem_cons_self ..) c hcm) hr hx

/-- **`res`'s leaf**: the result stored (`ResAt`: the point's `Vec`, its length the word at 80, the
values from 2944), `PR` across its writes (the stack and the result, an argument's region in no block
the call may free). -/
theorem res_leaf (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) res
      (fun g d => Base m0 g d ∧ PRes rt S σ0 m0 T pool wp cell dtpoff sc a s sp bytes g d) g st)
    (hm : Match (res.envAt k g st.data) RET.wkRes.S0 st1.data) :
    ResAt m0 s g st1.data ∧
      PR rt S σ0 m0 T pool wp cell dtpoff sc a (fromLayer a 0 s) sp bytes sp g st1.data
        (fun σ g d => PointAt S σ0 m0 T sc a (g 150) (g 151) s.point σ g d) (some 0) := by
  have hb := hA.p.1
  obtain ⟨hpr, h80, hv, hnz, hal, hv3⟩ := hA.p.2
  have hfx := hA.fixed
  have hAs : Std res := cut2_std
  obtain ⟨-, -, hw, hw0, hw8, hw16, hwv⟩ := RET.resCall
  let env := res.envAt k g st.data
  have hso := hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have h5 : g 5 = reg m0 .rdi := hfx.regs .rdi
  have hreg0 : env.regions[own 0]? = some (reg m0 .rdi, 96) := by
    rw [← h5]; exact regions_some (show res.rs[own 0]? = some (5, 96) from rfl)
  have h8 : env.regions[8]? = some (g 24, 3072) := by
    rw [show env.regions = res.regions g from rfl, hAs.region g (by decide)]; rfl
  have hnwr : (reg m0 .rdi).toNat + 96 ≤ 2 ^ 64 := (region_ok hpre res_mem).1
  /- the leaf's writes: the stack or the result -/
  have hR : ∀ x, InLim env RET.lims x → scratchRet m0 S x ∨ InRange (reg m0 .rdi) 96 x := by
    rintro x ⟨q, hq, b, sz, hrb, h1, h2⟩
    simp only [RET.lims, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl (E.stackLim_scratch hpre hS hAs hfx hb (lim := [(8, 0, 3072)]) (by decide)
        ⟨_, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩)
    · exact .inl (E.stackLim_scratch hpre hS hAs hfx hb (lim := [(9, 0, 8)]) (by decide)
        ⟨_, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩)
    · rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      exact .inr ((inRange_iff hnwr).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩)
  have hresR : ∀ x, InRange (reg m0 .rdi) 96 x → InRegions (a.regions m0) x ∧ ¬InRegions (freedB a) x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    exact ⟨⟨_, res_mem, hx⟩, (res_apart hpre).2 i hi⟩
  have hheap : ∀ x, (RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) → ¬InRange (reg m0 .rdi) 96 x :=
    fun x hx hr => by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hr
      exact (res_not_heap hpre hi).1 hx
  have hhdr : ∀ i < 16, ¬InLim env RET.lims (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := fun i hi h => by
    have hx : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := inRange_add_self (by omega)
    rcases hR _ h with h | h
    · exact regions_not_stack hpre ⟨_, ps_mem, hx⟩ h
    · exact res_not_ps hpre (.inl rfl) hx h
  /- the point's bytes: none written -/
  have hptw : ∀ σ, PointAt S σ0 m0 T sc a (g 150) (g 151) s.point σ g st.data →
      ∀ i < 24 * s.point.length, ¬InLim env RET.lims (g 151 + BitVec.ofNat 64 i) := by
    intro σ hp i hi h
    rcases hp.2.2 with h0 | ⟨-, hh, -, -⟩
    · have := hp.1
      rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at this
      omega
    have hi' : i < 24 * (g 150).toNat := by have := hp.1; omega
    obtain ⟨hx, hns⟩ := handed_heap hh hi'
    rcases hR _ h with h | h
    · exact hns h
    · exact hheap _ hx h
  refine ⟨?_, hpr.frame hpre ⟨hm.df.trans hb.df, hb.loc, hb.ret⟩ (fun _ _ => rfl) hso hk
    (fun x hx => (hR x hx).imp_right (hresR x)) hhdr hpr.rest (fun σ hps => ?_) (fun σ _ hcb hx => ?_)⟩
  rotate_left
  · -- the `ProverState`: none of its bytes written
    refine PsAt.frameW hpre hps hso hk (W := InRange (reg m0 .rdi) 96) (fun x hx => (hR x hx).elim .inl (.inr ∘ .inr))
      (fun i hi => res_not_ps hpre (.inl rfl) (inRange_add_self hi)) (fun pv _ hprov c hc y hy => ?_)
      (fun i hi h => rc_not_regions hpre (inRange_add_self hi) (hresR _ h).1)
      (ProverAsm.Transcript.X64Tier.FsAt.keep (let ⟨_, hP, _⟩ := hps; hP.1) hso fun i hi h => ?_)
    · rcases psBlk_cases hc with hc | hc
      · exact hheap y (proof_heap hpre hprov ⟨c, hc, hy⟩).1
      · exact res_not_ps hpre (.inr hc) hy
    · have hx : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 i) :=
        inRange_add_self (Nat.lt_of_lt_of_le hi (by decide))
      rcases hR _ h with h | h
      · exact regions_not_stack hpre ⟨_, ps_mem, hx⟩ h
      · exact res_not_ps hpre (.inl rfl) hx h
  · -- the point's `Vec`: none of its bytes written
    obtain ⟨hle, hes, hc⟩ := hx
    refine ⟨hle, EsAt.keep hes hso (hptw σ ⟨hle, hes, hc⟩), hc.imp_right fun ⟨hl, hh, hnc, hpv⟩ =>
      ⟨hl, ⟨fun i hi => hk _ (hh.1 i hi), hh.2.1, hh.2.2⟩, fun h => hnc (hcb _ h), fun h w0 w8 => hpv h ?_ ?_⟩⟩
    · exact ProverAsm.Transcript.X64Tier.WordAt.keep w0 (fun q hq => (hso q hq).symm) fun i hi => by
        rw [addr_add]; exact hhdr i (by omega)
    · exact ProverAsm.Transcript.X64Tier.WordAt.keep w8 (fun q hq => (hso q hq).symm) fun i hi => by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]; exact hhdr _ (by omega)
  /- the result -/
  have hword : ∀ (o : Nat) (v : Sym), o + 8 ≤ 96 → (∀ t < 8, findWrite (own 0) (o + t) RET.wkRes.S0.mem = some (v, t)) →
      UsizeAt st1.data.dmem (off (reg m0 .rdi) o) (v.eval env).toNat := fun o v ho hw =>
    ProverAsm.Bus.X64.usizeAt_of_bytes (word_at hm hreg0 ho hw)
  have hload : ∀ (o n : Nat), UsizeAt st.data.dmem (g 24 + BitVec.ofNat 64 o) n → o + 8 ≤ 3072 →
      (Sym.load 8 o 8).eval env = BitVec.ofNat 64 n := fun o n h _ =>
    ProverAsm.Bus.X64.Coarsen.load_usize h8 h
  obtain ⟨σ, hrt, -, -, -, -, -, hpt⟩ := hpr.rt
  have hcap : (g 150).toNat < 2 ^ 63 := by
    rcases hpt.2.2 with h0 | ⟨hl, -⟩
    · rw [h0]; decide
    · have := (hrt.2.1.1.2.2 _ hl).2.2.2
      simp only at this
      omega
  have hlen := hword 16 _ (by omega) hw16
  rw [hload 80 _ h80 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h80.1; omega)] at hlen
  have hcapw := hword 0 (.var 150) (by omega) fun t ht => by rw [Nat.zero_add]; exact hw0 t ht
  have hptrw := hword 8 (.var 151) (by omega) hw8
  refine ⟨⟨⟨⟨(g 150).toNat, by rw [show off (reg m0 .rdi) 0 = reg m0 .rdi from BitVec.add_zero _] at hcapw; exact hcapw,
    hptrw, hlen, hpt.1, hcap, hnz, hal⟩, EsAt.keep hpt.2.1 hso (hptw σ hpt)⟩, ?_, hv3⟩,
    by rw [show off (reg m0 .rdi) 0 = reg m0 .rdi from BitVec.add_zero _] at hcapw; exact hcapw⟩
  /- the values: the result's bytes 24 to 96 are the local area's from 2944 -/
  refine ⟨by unfold NoWrap; rw [hv3]; rw [toNat_add_ofNat _ _ (by omega)]; omega, fun i hi => ?_⟩
  rw [esBytes_length, hv3] at hi
  have hq : i / 8 < 9 := by omega
  have ht : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hfw := hwv (i / 8) hq (i % 8) ht
  rw [show 24 + 8 * (i / 8) + i % 8 = 24 + i by omega] at hfw
  rw [off, addr_add, hm.mem (own 0) _ 96 hreg0 (24 + i) (by omega)]
  unfold memByte
  rw [hfw]
  simp only
  rw [show Sym.eval env (Sym.load 8 (2944 + 8 * (i / 8)) 8) = env.load 8 (2944 + 8 * (i / 8)) 8 from rfl,
    byteOf_load ht (by decide), Env.base_eq h8, show 2944 + 8 * (i / 8) + i % 8 = 2944 + i by omega]
  have := hv.2 i (by rw [esBytes_length, hv3]; omega)
  rw [addr_add] at this
  rw [show env.mem0 = st.data.dmem from rfl, this]
  rfl

omit [Host] in
theorem mem_zip_map {α β : Type} {l : List α} {f : α → β} {p : α × β} (hp : p ∈ l.zip (l.map f)) :
    ∃ x ∈ l, p = (x, f x) := by
  induction l with
  | nil => cases hp
  | cons y l ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨y, List.mem_cons_self .., rfl⟩
    · obtain ⟨x, hx, rfl⟩ := ih hp
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

omit [Host] in
theorem dropKeys_mem {len : Fin 3 → Nat} {k : BlkKey} (hk : k ∈ dropKeys len) :
    (∃ t, k = .vec t) ∨ ∃ t j, k = .lvl t j := by
  simp only [dropKeys, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton] at hk
  obtain ⟨t, -, ⟨j, -, rfl⟩ | rfl⟩ := hk
  · exact .inr ⟨t, j, rfl⟩
  · exact .inl ⟨t, rfl⟩

omit [Host] in
/-- A block of header `j` of `hs`, its `Vec` header `f` of it. -/
theorem mem_block_map {hs : List (BitVec 64 × Nat)} {f : BitVec 64 × Nat → TranscriptTier.VecHdr} {j : Nat}
    (h1 : j < (hs.map f).length) (h2 : j < hs.length) {a : BitVec 64} {n : Nat} (he : hs[j]? = some (a, n))
    {b : BitVec 64 × Nat} (hb : b ∈ (f (a, n)).block n) : b ∈ ((hs.map f)[j]'h1).block (hs[j]'h2).2 := by
  have e : hs[j]'h2 = (a, n) := (List.getElem?_eq_some_iff.mp he).2
  rw [List.getElem_map, e]
  exact hb

/-- **`res → dg`**: the result stored (`res_leaf`), the layers' drop glue (`DropVecsSpec`) frees the
layers' blocks (`blocks_eq`, `blkOf_good`): `PRet` with the three clones to free. Every block `RET`
keeps is another block than those (`CallApart`, `ProofApart`, `PointAt`), so stays live and apart. -/
theorem res_dg (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hdrop : DropVecsSpec dropLayerVecsLabel layerVecsHdrs rt Sr)
    {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) res
      (fun g d => Base m0 g d ∧ PRes rt S σ0 m0 T pool wp cell dtpoff sc a s sp bytes g d) g st)
    (hm : Match (res.envAt k g st.data) RET.wkRes.S0 st1.data)
    (hpc : Stop.Ok (res.envAt k g st.data) k st1 (.call dropLayerVecsLabel RET.dg.i)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) RET.dg
      (fun g d => Base m0 g d ∧ PRet rt S σ0 m0 T pool wp cell dtpoff sc a s sp bytes 0 g d)
      (gC [] [] [] (res.envAt k g st.data) st2.data) st2) st1 := by
  have hb := hA.p.1
  have hfx := hA.fixed
  have hAs : Std res := cut2_std
  have hBs : Std RET.dg := cut2_std
  let env := res.envAt k g st.data
  obtain ⟨hrsp, hrdi, hw, -⟩ := RET.resCall
  have hl := hb.loc
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  obtain ⟨hRes, hpr1⟩ := res_leaf hpre hS hA hm
  obtain ⟨σ, hrt, hlive, hpool, hcl, hps, hly, hpt⟩ := hpr1.rt
  have hla := hrt.2.1.1
  have hstk : ∀ y, scratchRet st1.data Sr y → scratchRet m0 S y := fun y hy => (callee_stack hpre hSr hl hr hy).1
  have hloc := hl
  obtain ⟨-, hl1, hl2⟩ := hloc
  have hS0 := (pre_stack hpre).1
  have hS1 := (pre_stack hpre).2.1
  /- the callee's stack: below the local area -/
  have hbelow : ∀ y, scratchRet st1.data Sr y → y.toNat < (g 24).toNat := fun y hy => by
    have h8 : (g 24 - 8#64).toNat = (g 24).toNat - 8 := toNat_sub_ofNat (by omega)
    unfold scratchRet at hy
    rw [hr, inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at hy
    omega
  /- the glue's argument: the layers' `Vec`s at 2624 -/
  let L := g 24 + BitVec.ofNat 64 2624
  have hL : reg st1.data .rdi = L := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show env.base 8 + BitVec.ofInt 64 2624 = _
    rw [hAs.base (by omega)]
    rfl
  have h8 : env.regions[8]? = some (g 24, 3072) := by
    rw [show env.regions = res.regions g from rfl, hAs.region g (by decide)]; rfl
  have hcp : ∀ q < 9, UsizeAt st1.data.dmem (off L (8 * q)) (g (120 + q)).toNat := fun q hq => by
    have := usize_unwritten hm h8 (o := 2624 + 8 * q) (by omega) (fun t ht => RET.resCp q hq t ht)
      (BL.known_usize hA (by rfl) (o := 2624 + 8 * q) (v := .var (120 + q))
        (by simp only [res, cut3, cut2, R.wCp, R.nine]; simp; omega))
    rwa [show off (g 24) (2624 + 8 * q) = off L (8 * q) from (off_off _ _ _).symm] at this
  have hcapW : ∀ t : Fin 3, UsizeAt st1.data.dmem (off L (24 * t.val)) (g (120 + 3 * t.val)).toNat := fun t => by
    have := hcp (3 * t.val) (by omega); rwa [show 8 * (3 * t.val) = 24 * t.val by omega] at this
  have hptrW : ∀ t : Fin 3, UsizeAt st1.data.dmem (off L (24 * t.val + 8)) (g (121 + 3 * t.val)).toNat := fun t => by
    have := hcp (3 * t.val + 1) (by omega)
    rwa [show 8 * (3 * t.val + 1) = 24 * t.val + 8 by omega, show 120 + (3 * t.val + 1) = 121 + 3 * t.val by omega]
      at this
  have hlenW : ∀ t : Fin 3, UsizeAt st1.data.dmem (off L (24 * t.val + 16)) (g (122 + 3 * t.val)).toNat := fun t => by
    have := hcp (3 * t.val + 2) (by omega)
    rwa [show 8 * (3 * t.val + 2) = 24 * t.val + 16 by omega, show 120 + (3 * t.val + 2) = 122 + 3 * t.val by omega]
      at this
  let len : Fin 3 → Nat := fun t => (g (122 + 3 * t.val)).toNat
  let ptr : Fin 3 → BitVec 64 := fun t => g (121 + 3 * t.val)
  let blocks := (dropKeys len).flatMap (blkOf st1.data.dmem L ptr)
  have hly' : ∀ t : Fin 3, ∃ ls, LayersAt σ0 m0 T sc.lines a σ st1.data (g (120 + 3 * t.val)) (g (121 + 3 * t.val))
      (g (122 + 3 * t.val)) ls := fun t => let ⟨ls, h, _⟩ := hly t; ⟨ls, h⟩
  have hgood : ∀ b ∈ blocks, (∃ k ∈ dropKeys len, KeyBlk T sc a g st1.data k b) ∧ b ∈ σ.live ∧ 0 < b.2 ∧
      ∀ i < b.2, RtMem σ0 T sc.lines m0.dmem (b.1 + BitVec.ofNat 64 i) ∨ InRegions a.taken (b.1 + BitVec.ofNat 64 i) :=
    fun b hb => by
      obtain ⟨k, hk, hbk⟩ := List.mem_flatMap.mp hb
      obtain ⟨h1, h2, h3, h4⟩ := blkOf_good hly' hcapW hptrW hk hbk
      exact ⟨⟨k, hk, h1⟩, h2, h3, h4⟩
  have hnd : blocks.Nodup := drop_nodup hpr1.callApart fun k hk b hb =>
    let h := blkOf_good hly' hcapW hptrW hk hb; ⟨h.1, h.2.2.1⟩
  have hheapB : ∀ y, InRegions blocks y → RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y := by
    rintro y ⟨e, he, hy⟩
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hy
    exact ((hgood e he).2.2.2 i hi).imp_right taken_freed
  /- a block of the call's of another key is none of the glue's -/
  have hkey : ∀ c, CallBlk T sc a g st1.data c → (∀ k ∈ dropKeys len, ¬KeyBlk T sc a g st1.data k c) → c ∉ blocks :=
    fun c _ hk hc => let ⟨⟨k, hk', h⟩, _⟩ := hgood c hc; hk k hk' h
  have hcb_not : ∀ c, ¬CallBlk T sc a g st1.data c → c ∉ blocks := fun c hn hc =>
    let ⟨⟨k, _, h⟩, _⟩ := hgood c hc; hn (callBlk_iff.mpr ⟨k, h⟩)
  have hnotin : ∀ c ∈ σ.live, c ∉ blocks → ∀ y, InRange c.1 c.2 y → ¬InRegions blocks y :=
    fun c hc hn y hy ⟨e, he, hye⟩ => live_not_in hla (hgood e he).2.1 hc (fun h => hn (h ▸ he)) hy hye
  /- the glue's precondition -/
  have hpre1 : DropVecsPre rt Sr σ layerVecsHdrs ((layerVecsHdrs st1.data).map fun p => hdrOf st1.data.dmem p.1)
      st1.data := by
    unfold DropVecsPre
    rw [show vecBlocks (layerVecsHdrs st1.data) ((layerVecsHdrs st1.data).map fun p => hdrOf st1.data.dmem p.1) = blocks
      from blocks_eq hL hptrW hlenW]
    refine ⟨callee_rtPreM hpre hSr hl hr hk0 hrt, hm.df.trans hb.df, (List.length_map _).symm, fun p hp => ?_, ?_,
      fun b hb => ⟨(hgood b hb).2.1, (hla.2.2 b (hgood b hb).2.1).1, (hla.2.2 b (hgood b hb).2.1).2.1⟩,
      ⟨fun r hrr => ?_, List.pairwise_cons.mpr ⟨fun e he => ?_, hnd.pairwise_of_forall_ne fun b hb c hc hne =>
        live_apart hla (hgood b hb).2.1 (hgood c hc).2.1 hne⟩⟩⟩
    · -- a header: its words, its block's size, off the callee's stack, none of the runtime's
      obtain ⟨x, hx, rfl⟩ := mem_zip_map hp
      rw [layerVecsHdrs_eq hL hptrW hlenW] at hx
      simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
      obtain ⟨t, -, ⟨j, hj, rfl⟩ | rfl⟩ := hx
      · obtain ⟨ls, ⟨hlen, hle, hlv, hnew, hlay⟩, -⟩ := hly t
        have hj' : j < ls.length := by rw [← hlen]; exact hj
        obtain ⟨cap, q, u0, u8, u16, -, -, hblk⟩ := hlay j hj'
        have hmap24 : Mapped st1.data.dmem (off (g (121 + 3 * t.val)) (24 * j)) 24 :=
          Mapped.append (Mapped.append (UsizeAt.mapped u0) (UsizeAt.mapped u8)) (UsizeAt.mapped u16)
        rw [hdrOf_eq u0 (by rw [off_off] at u8 ⊢; exact u8)]
        have hcapl : cap < 2 ^ 64 := u0.1
        have hin : ∀ i < 24, InRange (g (121 + 3 * t.val)) (24 * (g (120 + 3 * t.val)).toNat)
            (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i) := fun i hi => by
          rw [off, addr_add]; exact inRange_add_self (by omega)
        have hlvp := hla.2.2 _ hlv
        refine ⟨⟨wordAt_of_usizeAt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapl]; exact u0),
          wordAt_of_usizeAt (show UsizeAt _ (off (off _ (24 * j)) 8) _ by rw [off_off] at u8 ⊢; exact u8)⟩,
          ?_, hmap24, ⟨?_, ?_⟩, fun y ⟨r, hr, hy⟩ ho => ?_⟩
        · show 24 * (BitVec.ofNat 64 cap).toNat < 2 ^ 63
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapl]
          rcases hblk with h0 | ⟨hl', -⟩
          · rw [h0]; omega
          · have := (hla.2.2 _ hl').2.2.2
            simp only at this
            exact this
        · unfold NoWrap; have := hlvp.2.1; unfold NoWrap at this; simp only at this
          rw [off, toNat_add_ofNat _ _ (by omega)]; omega
        · refine LayoutTables.apart_of_sep (Q := fun y => ¬scratchRet st1.data Sr y) (by decide) (by omega)
            (fun i hi hy => ?_) fun i hi h => h (inRange_add_self hi)
          obtain ⟨i', hi', he⟩ := ProverAsm.Transcript.X64Tier.InRange.exists (hin i hi)
          rw [he] at hy
          exact rtMemT_not_stack hpre ((hnew.2.2 i' hi').1.imp_right taken_freed) (hstk _ hy)
        · obtain rfl := List.mem_singleton.mp hr
          obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hy
          obtain ⟨i', hi', he⟩ := ProverAsm.Transcript.X64Tier.InRange.exists (hin i hi)
          rw [he] at ho
          exact hla.1 _ hlv i' hi' ho
      · rw [hdrOf_eq (hcapW t) (by rw [off_off]; exact hptrW t), BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hmap24 : Mapped st1.data.dmem (off L (24 * t.val)) 24 :=
          Mapped.append (Mapped.append (UsizeAt.mapped (hcapW t)) (by rw [off_off]; exact UsizeAt.mapped (hptrW t)))
            (by rw [off_off]; exact UsizeAt.mapped (hlenW t))
        have hx : ∀ i < 24, scratchRet m0 S (off L (24 * t.val) + BitVec.ofNat 64 i) ∧
            (g 24).toNat ≤ (off L (24 * t.val) + BitVec.ofNat 64 i).toNat := fun i hi => by
          have he : off L (24 * t.val) + BitVec.ofNat 64 i = g 24 + BitVec.ofNat 64 (2624 + 24 * t.val + i) := by
            show g 24 + BitVec.ofNat 64 2624 + BitVec.ofNat 64 (24 * t.val) + BitVec.ofNat 64 i = _
            rw [addr_add, addr_add, Nat.add_assoc]
          have ht := t.isLt
          have hy : (g 24 + BitVec.ofNat 64 (2624 + 24 * t.val + i)).toNat = (g 24).toNat + (2624 + 24 * t.val + i) :=
            toNat_add_ofNat _ _ (by omega)
          rw [he]
          exact ⟨E.stackLim_scratch hpre hS hAs hfx hb (lim := [(8, 0, 3072)]) (by decide)
            ⟨_, List.mem_singleton_self _, g 24, 3072, h8, show (g 24).toNat + 0 ≤ _ by rw [hy]; omega,
              show _ < (g 24).toNat + 3072 by rw [hy]; omega⟩, by rw [hy]; omega⟩
        refine ⟨⟨wordAt_of_usizeAt (hcapW t), wordAt_of_usizeAt (show UsizeAt _ (off (off L (24 * t.val)) 8) _ by
          rw [off_off]; exact hptrW t)⟩, ?_, hmap24, ⟨?_, ?_⟩, fun y ⟨r, hr, hy⟩ ho => ?_⟩
        · obtain ⟨ls, ⟨-, -, hlv, -⟩, -⟩ := hly t
          have := (hla.2.2 _ hlv).2.2.2
          simp only at this
          exact this
        · have ht := t.isLt
          have he : off L (24 * t.val) = g 24 + BitVec.ofNat 64 (2624 + 24 * t.val) := by
            show g 24 + BitVec.ofNat 64 2624 + BitVec.ofNat 64 (24 * t.val) = _
            rw [addr_add]
          unfold NoWrap; rw [he, toNat_add_ofNat _ _ (by omega)]; omega
        · exact LayoutTables.apart_of_sep (Q := fun y => ¬scratchRet st1.data Sr y) (by decide) (by omega)
            (fun i hi hy => by simp only at hy; have := hbelow _ hy; have := (hx i hi).2; omega)
            fun i hi h => h (inRange_add_self hi)
        · obtain rfl := List.mem_singleton.mp hr
          obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hy
          exact rtMemT_not_stack hpre (hrt.2.2 _ ho) (hx i hi).1
    · -- each header is none of the blocks up to its own
      have hbl : vecBlocks (layerVecsHdrs st1.data)
          ((layerVecsHdrs st1.data).map fun p => hdrOf st1.data.dmem p.1) = blocks := blocks_eq hL hptrW hlenW
      refine LayerVecs.ordered_of (List.length_map _).symm ⟨fun r hr => ?_, ?_⟩ fun j hj i hi => ?_
      · rw [hbl] at hr; exact (hla.2.2 r (hgood r hr).2.1).2.1
      · rw [hbl]
        exact hnd.pairwise_of_forall_ne fun b hb c hc hne => live_apart hla (hgood b hb).2.1 (hgood c hc).2.1 hne
      obtain ⟨t, ht, i0, hi0, rfl⟩ := LayerVecs.hdr_index st1.data hj
      have hnT : LayerVecs.nT st1.data t = (g (122 + 3 * t)).toNat := by
        unfold LayerVecs.nT; rw [hL]; exact (wordAt_of_usizeAt (hlenW ⟨t, ht⟩)).2
      have hpT : LayerVecs.pT st1.data t = g (121 + 3 * t) := by
        unfold LayerVecs.pT; rw [hL, (wordAt_of_usizeAt (hptrW ⟨t, ht⟩)).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rcases Nat.lt_or_ge i0 (LayerVecs.nT st1.data t) with hlt | hge
      · -- an inner header: in its tree's outer block, a later header's
        have hh := LayerVecs.hdr_inner st1.data ht hlt
        have ho := LayerVecs.hdr_outer st1.data ht
        obtain ⟨hj2, he⟩ := List.getElem?_eq_some_iff.mp hh
        obtain ⟨hj', he'⟩ := List.getElem?_eq_some_iff.mp ho
        obtain ⟨ls, ⟨hlen, hle, -, -, -⟩, -⟩ := hly ⟨t, ht⟩
        have hcap0 : i0 < (g (120 + 3 * t)).toNat := by rw [hnT] at hlt; simp only at hlen hle; omega
        have hhv : hdrOf st1.data.dmem (off (reg st1.data .rdi) (24 * t)) = ⟨g (120 + 3 * t), g (121 + 3 * t)⟩ := by
          rw [hL, hdrOf_eq (hcapW ⟨t, ht⟩) (by rw [off_off]; exact hptrW ⟨t, ht⟩), BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hbm : (g (121 + 3 * t), 24 * (g (120 + 3 * t)).toNat) ∈
            (⟨g (120 + 3 * t), g (121 + 3 * t)⟩ : TranscriptTier.VecHdr).block 24 := by
          unfold TranscriptTier.VecHdr.block
          split
          · next h0 =>
            have h0' : g (120 + 3 * t) = 0 := h0
            rw [h0'] at hcap0
            exact absurd hcap0 (Nat.not_lt_zero _)
          · exact List.mem_singleton_self _
        refine .inr ⟨_, hj', by omega, (g (121 + 3 * t), 24 * (g (120 + 3 * t)).toNat),
          mem_block_map _ hj' ho (by rw [hhv]; exact hbm), ?_⟩
        · rw [he, hpT, off, off, addr_add]
          exact inRange_add_self (by omega)
      · -- an outer header: on the stack, none of the blocks
        have hi0' : i0 = LayerVecs.nT st1.data t := by omega
        subst hi0'
        have ho := LayerVecs.hdr_outer st1.data ht
        obtain ⟨hj', he'⟩ := List.getElem?_eq_some_iff.mp ho
        refine .inl ?_
        rw [hbl, he', hL]
        rintro ⟨e, he, hye⟩
        have hy : scratchRet m0 S (off L (24 * t) + BitVec.ofNat 64 i) := by
          have hee : off L (24 * t) + BitVec.ofNat 64 i = g 24 + BitVec.ofNat 64 (2624 + 24 * t + i) := by
            show g 24 + BitVec.ofNat 64 2624 + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 i = _
            rw [addr_add, addr_add, Nat.add_assoc]
          have hy : (g 24 + BitVec.ofNat 64 (2624 + 24 * t + i)).toNat = (g 24).toNat + (2624 + 24 * t + i) :=
            toNat_add_ofNat _ _ (by omega)
          rw [hee]
          exact E.stackLim_scratch hpre hS hAs hfx hb (lim := [(8, 0, 3072)]) (by decide)
            ⟨_, List.mem_singleton_self _, g 24, 3072, h8, show (g 24).toNat + 0 ≤ _ by rw [hy]; omega,
              show _ < (g 24).toNat + 3072 by rw [hy]; omega⟩
        obtain ⟨i', hi', hie⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hye
        have := (hgood e he).2.2.2 i' hi'
        rw [← hie] at this
        exact rtMemT_not_stack hpre (this.imp_right taken_freed) hy
    · -- the regions do not wrap around
      rcases List.mem_cons.mp hrr with rfl | hr'
      · unfold NoWrap TranscriptTier.stackRegion
        have hso := callee_stackOk hpre hSr hl hr hk0
        rw [toNat_sub_ofNat hso.1]; have := hso.2.1; omega
      · exact (hla.2.2 r (hgood r hr').2.1).2.1
    · -- the callee's stack apart from the blocks
      refine LayoutTables.apart_of_sep (Q := fun y => scratchRet st1.data Sr y)
        (by simp only [TranscriptTier.stackRegion]; omega) (hgood e he).2.2.1
        (fun i hi => inRange_add_self hi) fun i hi h => ?_
      exact rtMemT_not_stack hpre (((hgood e he).2.2.2 i hi).imp_right taken_freed) (hstk _ h)
  have hblocks : vecBlocks (layerVecsHdrs st1.data)
      ((layerVecsHdrs st1.data).map fun p => hdrOf st1.data.dmem p.1) = blocks := blocks_eq hL hptrW hlenW
  have hreg0 : env.regions[own 0]? = some (reg m0 .rdi, 96) := by
    have h5 : g 5 = reg m0 .rdi := hfx.regs .rdi
    rw [← h5]; exact regions_some (show res.rs[own 0]? = some (5, 96) from rfl)
  have hnwr : (reg m0 .rdi).toNat + 96 ≤ 2 ^ 64 := (region_ok hpre res_mem).1
  have hresIn : ∀ x, InLim env [(own 0, 0, 96)] x → ∃ i < 96, x = reg m0 .rdi + BitVec.ofNat 64 i := by
    rintro x ⟨q, hq, b, sz, hrb, h1, h2⟩
    obtain rfl := List.mem_singleton.mp hq
    rw [hreg0] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    exact ProverAsm.Transcript.X64Tier.InRange.exists
      ((inRange_iff hnwr).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩)
  have hb1 : Base m0 g st1.data := hpr1.base
  have hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      ¬(RtFoot σ Sr st1.data (b + BitVec.ofNat 64 i) ∨ InRegions blocks (b + BitVec.ofNat 64 i)) := by
    intro r b n hbr i hi h
    have hr26 : r < 26 := (show res.rs.length = 26 by decide) ▸ regions_lt (B := res) hbr
    rcases (show r < 25 ∨ r = 25 by omega) with hr25 | rfl
    · rcases h with h | h
      · exact BL.rt_apart hpre hS hSr hAs (fun r hr => by simp [res, cut3, cut2] at hr; omega) (cut3_task g) hA
          hpr1.task hk1 hr hrt (fun r hr b n hbr i hi => by
            have : r < 26 := (show res.rs.length = 26 by decide) ▸ regions_lt (B := res) hbr
            obtain rfl : r = 25 := by omega
            rw [show (25 : Nat) = own 0 from rfl, hreg0] at hbr
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
            obtain ⟨hnh, hns, hmap⟩ := res_not_heap hpre (σ0 := σ0) (T := T) (sc := sc) (a := a) (S := S) hi
            refine ⟨fun h => ?_, hns⟩
            rcases h with h | h | h
            · exact hnh (hrt.2.2 _ h)
            · exact hns (hstk _ (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
            · have := hk0 _ hmap
              rw [Option.isNone_iff_eq_none.mp h] at this
              cases this) r b n hbr i hi h
      · exact std_not_heap hpre hS hAs (fun r hr => by simpa [res, cut3, cut2] using hr) (cut3_task g) hA hpr1.task
          hr25 hbr hi (hheapB _ h)
    · rw [show (25 : Nat) = own 0 from rfl, hreg0] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      obtain ⟨hnh, hns, hmap⟩ := res_not_heap hpre (σ0 := σ0) (T := T) (sc := sc) (a := a) (S := S) hi
      rcases h with (h | h | h) | h
      · exact hnh (hrt.2.2 _ h)
      · exact hns (hstk _ (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
      · have := hk0 _ hmap
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · exact hnh (hheapB _ h)
  refine pcall hpre hS hAs hBs hA hm hpc (hdrop σ _) hpre1 (σ := []) (res := []) (resM := []) (p := 25)
    (lim := RET.lims) (clim := []) RET.callResDg (by decide) (by decide) (fun q hq => ?_)
    (Rc := fun x => RtFoot σ Sr st1.data x ∨ InRegions blocks x) fun st2 ⟨σ', hpost, hdf2, hperm⟩ => ?_
  · simp only [show res.dirty.tail = [(24, 0, 1)] from rfl, RET.lims, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inr fun x h st2 => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide)
        (by simp [gC]; rfl) h)
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr fun x h _ => .inr (.inr (let ⟨i, hi, e⟩ := hresIn x h; e ▸ ⟨_, res_mem, inRange_add_self hi⟩))
  rw [hblocks] at hpost hperm
  obtain ⟨hce, hrt2⟩ := rt_callEffE hpre hSr hA hm hr (List.Subset.refl _) hrt hpost
    (E := InRegions blocks) hheapB (clim := []) (fun _ h => .inr h) (fun x h _ => hheapB x h) hap
    (B := RET.dg) (p := 25) (g' := gC [] [] [] env st2.data)
  have hg2 : ∀ j, gC [] [] [] env st2.data j = g j := fun j => by simp [gC]; rfl
  have hso2 := hpost.2.2.2.1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  have hW : ∀ y, ¬σ.own y → ¬scratchRet m0 S y → ¬InRegions blocks y → (st1.data.dmem.get? y).isSome →
      ¬(σ.own y ∨ scratch st1.data Sr y ∨ InRegions blocks y ∨ (st1.data.dmem.get? y).isNone) := fun y h1 h2 h3 h4 h => by
    rcases h with h | h | h | h
    · exact h1 h
    · exact h2 (hstk y (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
    · exact h3 h
    · rw [Option.isNone_iff_eq_none.mp h] at h4; cases h4
  have hkl : ∀ b ∈ σ.live, b ∉ blocks → b ∈ σ'.live := fun b hb hn =>
    (List.mem_append.mp (hperm.mem_iff.mp hb)).resolve_left hn
  obtain ⟨lines, hpr, -⟩ := id hpool
  have hcell : ∀ j < T, ∀ o, 8 ≤ o → o < 24 → ¬(σ.own (scratchCell (sc.tbs j) sc.off + BitVec.ofNat 64 o) ∨
      scratch st1.data Sr (scratchCell (sc.tbs j) sc.off + BitVec.ofNat 64 o) ∨
      InRegions blocks (scratchCell (sc.tbs j) sc.off + BitVec.ofNat 64 o) ∨
      (st1.data.dmem.get? (scratchCell (sc.tbs j) sc.off + BitVec.ofNat 64 o)).isNone) := fun j hj o _ ho hx => by
    have hf : PoolFoot T pool wp cell sc (scratchCell (sc.tbs j) sc.off + BitVec.ofNat 64 o) :=
      .inr (.inr (.inr (.inr ⟨j, hj, inRange_add_self (Nat.lt_of_lt_of_le ho (by decide))⟩)))
    rcases hx with h | h | h | h
    · exact foot_not_pool hpre hSr hl hr hrt hpr hf (.inl h)
    · exact foot_not_pool hpre hSr hl hr hrt hpr hf (.inr (.inl h))
    · exact heap_not_pool hpre (hheapB _ h) hf
    · exact foot_not_pool hpre hSr hl hr hrt hpr hf (.inr (.inr h))
  have hhdr : ∀ i < 16, ¬(σ.own (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) ∨
      scratch st1.data Sr (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) ∨
      InRegions blocks (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) ∨
      (st1.data.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 (240 + i))).isNone) := fun i hi => by
    have hx : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := inRange_add_self (by omega)
    have hps' : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
        (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := ⟨_, List.mem_append_left _ ps_mem, hx⟩
    exact hW _ (psRc_not_own hpre hrt (.inl hx)) (regionsRc_not_stack hpre hps')
      (fun h => psRc_not_heap hpre (.inl hx) (hheapB _ h)) (hk0 _ (regionsRc_mapped hpre hps'))
  have hres : ResAt m0 s (gC [] [] [] env st2.data) st1.data := by unfold ResAt; rw [hg2 150, hg2 151]; exact hRes
  refine ⟨hce, fresh2_none (by decide), fun q hq => by simp [RET.dg, cut3, cut2] at hq,
    fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [RET.dg, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil), hdf2, Base.next (fun j _ => hg2 j) hb1 hdf2,
    (show gC [] [] [] env st2.data taskG = _ by rw [hg2]; exact hpr1.task), hpr1.ones.keep fun j _ _ => hg2 j,
    Rest.done hpr1.rest, hres.keep hso2 (fun i hi => ?_) (fun i hi => ?_),
    (sep0 hpre hpr1.proofApart hpr1.callApart hcl hpt).keep (fun j _ => hg2 j) hso2 hhdr hcell,
    σ', hrt2, fun b hb h1 h2 => hkl b (hlive b hb h1 h2) fun hbk => ?_,
    PoolNow.rtCall hpre hSr hl hr hrt hpool hpost (F := fun b => b ∉ blocks)
      (fun b hb hn => hkl b hb hn) (fun lines hpr j hj hpos' hbk => ?_) (fun x h => heap_not_pool hpre (hheapB x h)),
    fun t _ => ?_,
    PsAt.rtCallF hpre hSr hl hr hps hrt hpost (F := fun b => b ∉ blocks) (fun b hb hn => hkl b hb hn)
      (fun pv w0 w8 c hc => ?_)
      (fun x hx => ⟨fun h => psRc_not_heap hpre h (hheapB x hx), fun b hb hn hxb => hnotin b hb hn x hxb hx⟩), ?_⟩
  · -- the result
    obtain ⟨hnh, hns, hmap⟩ := res_not_heap hpre (σ0 := σ0) (T := T) (sc := sc) (a := a) (S := S) hi
    exact hW _ (fun ho => hnh (hrt.2.2 _ ho)) hns (fun h => hnh (hheapB _ h)) (hk0 _ hmap)
  · -- the point: its block live, none of the glue's
    obtain ⟨hz, hlp, hh, hi'⟩ := hRes.pt (hpt.2.2.imp_right fun ⟨hl, hh, _, _⟩ => ⟨hl, hh⟩) hi
    show ¬_
    rw [hg2 151]
    have hnb : (g 151, 24 * (g 150).toNat) ∉ blocks := by
      rcases hpt.2.2 with h0 | ⟨-, -, hnc, -⟩
      · exact absurd h0 hz
      · exact hcb_not _ hnc
    exact hW _ (hla.1 _ hlp i hi') (hh.2.2 i hi').2.2 (hnotin _ hlp hnb _ (inRange_add_self hi')) (hh.1 i hi')
  · -- an entry's live block the call may not take: none of the glue's
    obtain ⟨⟨_, -, -⟩, -, hpos, hbyte⟩ := hgood b hbk
    apply live0_not_freed hpre hb h1 h2 hpos
    rcases hbyte 0 hpos with (h | h | ⟨j, hj, h⟩) | ⟨r, hr, hx⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), h⟩)
    · exact .inr (.inr ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hx⟩)
  · -- a worker's lines: none of the glue's
    obtain ⟨⟨-, w8, w16, -⟩, -⟩ := hpr.2.2.2 j hj
    obtain ⟨⟨k, hk, hkb⟩, -⟩ := hgood _ hbk
    have := hpr1.callApart (.line j) k _ ⟨hj, _, _, w8, w16, hpos', rfl⟩ hkb (by
      simp only [lineBlock, lineBytes]; omega)
    subst this
    rcases dropKeys_mem hk with ⟨t, h⟩ | ⟨t, j', h⟩ <;> cases h
  · -- the clones: none of the glue's
    show E.CloneOk σ0 m0 σ' st2.data (gC [] [] [] env st2.data (E.blkG t)) (a.leaves t).ones
    rw [hg2]
    have hc := hcl t
    have hnb : (a.leaves t).ones ≠ [] → (g (E.blkG t), 16 * (a.leaves t).ones.length) ∉ blocks := fun hn hbk => by
      obtain ⟨⟨k, hk, hkb⟩, -, hpos, -⟩ := hgood _ hbk
      have := hpr1.callApart (.clone t) k _ ⟨hn, rfl⟩ hkb hpos
      subst this
      rcases dropKeys_mem hk with ⟨t', h⟩ | ⟨t', j', h⟩ <;> cases h
    refine hc.keepF hk2 hso2 (fun hn hl' i hi => ?_) (fun hn hl' => hkl _ hl' (hnb hn)) hrt2.2.1.1.1
    rcases hc with h0 | ⟨-, -, ⟨hmp', -, hbn'⟩, -⟩
    · exact absurd h0.1 hn
    exact hW _ (hla.1 _ hl' i hi) (fun h => new_not_stack hpre (hbn' i hi).1 h)
      (hnotin _ hl' (hnb hn) _ (inRange_add_self hi)) (hmp' i hi)
  · -- the `ProverState`'s blocks: none of the glue's
    intro hbk
    obtain ⟨⟨k, -, hkb⟩, -, hpos, hbyte⟩ := hgood _ hbk
    rcases psBlk_cases hc with hc | hc
    · exact hpr1.proofApart pv w0 w8 c hc (callBlk_iff.mpr ⟨k, hkb⟩)
    · have hx : InRange c.1 c.2 (c.1 + BitVec.ofNat 64 0) := inRange_add_self hpos
      rcases hbyte 0 hpos with h | h
      · exact regions_not_rtMem hpre ⟨c, psHeap_mem hc, hx⟩ h
      · exact psBlk_not_taken hpre hc hx h
  · -- the point's block: live, handed out during the call
    show PtBlk S σ0 m0 T sc a (gC [] [] [] env st2.data 150) (gC [] [] [] env st2.data 151) σ' st2.data
    rw [hg2 150, hg2 151]
    rcases hpt.2.2 with h0 | ⟨hlp, hh, hnc, -⟩
    · exact .inl h0
    have hnb := hcb_not _ hnc
    exact .inr ⟨hkl _ hlp hnb, fun i hi => hk2 _ (hh.1 i hi), hh.2.1,
      fun i hi => ⟨(hh.2.2 i hi).1, hrt2.2.1.1.1 _ (hkl _ hlp hnb) i hi, (hh.2.2 i hi).2.2⟩⟩

end

end

end ProverAsm.Bus.X64.Products.R
