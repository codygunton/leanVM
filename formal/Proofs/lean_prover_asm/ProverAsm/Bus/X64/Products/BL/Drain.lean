module

public import ProverAsm.Bus.X64.Products.BL.Join

/-!
# `gkr::prove_products_with`: `BL`'s `drain` of `next_level`'s job (directives 782 to 787)

At `c782` the job is published (`pubW`: `Pool::job`, the counter `0`) and the pool is between the
publication and the join (`PoolPub` at `PubOff`). `drain` (`next_site`, `DrainSpecRaceFree` with
`NextLevelJobSpec`) leaves `next`'s block holding the level's products (`NextPost.esAt`), the
runtime gone to `σ'` (`RtStep`), the pool still between the publication and the join
(`PoolMid.dispatch`: `drain` writes only the counter, at `PubOff`).

- `dirty_pool`: a dispatch's cut's dirty ranges past the frame are `IN_TASK`'s byte and the `Pool`'s;
- `entry_keep`: a byte that no call of the function may write is at a cut as at the entry;
- `known_usizeR`: a word a cut knows in any region;
- `nlVt_slot`: `next_level`'s vtable's `call` slot holds its trampoline at a dispatch's cut
  (`VtablesAt`, kept by `Regions` and `RodataSafe` on `vtableRegions`);
- `OldRd.heapy`: a block `BL` reads is heap (memory a call may change at the entry, a block it may
  free) or an argument's, so no `Pool` byte (`pool_free`);
- `c782_c787`: the call.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverX64V3Clmul.Runtime (PubOff)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-- **After `drain`** (`c787`) of tree `t`: `XP`, and `next`'s block holding the level's products
(`mulPairsA` twice) of the current level `cur`, `build_layers`' stored level. -/
def X787 (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat) (a : ProductsArgs)
    (t : Fin 3) (pool : BitVec 64) : RtState → (Nat → BitVec 64) → MachineData → Prop :=
  fun σ g d => XP σ0 m0 T lines a t pool σ g d ∧ ∃ cur : List E, cur.length = (g 62).toNat ∧
    StoresLevel cur ((LeanVM.Prover.treeLayers a.D (a.P t)).getD (g 58).toNat #[]) ∧
    EsAt d.dmem (g 60) (LeanVM.Prover.mulPairsA (LeanVM.Prover.mulPairsA cur.toArray)).toList

/-- `next_level`'s vtable: its address and `dispatchVtables`' byte count. -/
abbrev nlVt [Kraken.Labels] : BitVec 64 × Nat := (addrOf nextLevelVtableLabel, vtableCall + 8)

theorem nlVt_gkr : (nextLevelVtableLabel, tramp5) ∈ gkrVtables :=
  List.mem_iff_getElem.mpr ⟨5, by decide, rfl⟩

theorem nlVt_mem [Kraken.Labels] : nlVt ∈ vtableRegions (dispatchVtables gkrVtables) :=
  List.mem_map.mpr ⟨(nextLevelVtableLabel, vtableCall + 8), List.mem_map.mpr ⟨_, nlVt_gkr, rfl⟩, rfl⟩

/-- A byte `8 ≤ i < 8 + n` past `a + o` is `i` past `a`. -/
theorem sub_off {a x : BitVec 64} {o n : Nat} (ho : o + n < 2 ^ 64) (h : InRange (a + BitVec.ofNat 64 o) n x) :
    o ≤ (x - a).toNat ∧ (x - a).toNat < o + n := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists h
  rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **A word a cut knows in its region `r`** (its base ghost `j`): the word at `o` holds the value's
`usize` (`known_usize` for any region). -/
theorem known_usizeR [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz Out H c P g st) {r j n : Nat}
    (hr : c.rs[r]? = some (j, n)) {o : Nat} {v : Sym} (hw : (⟨r, o, 8, v⟩ : Write) ∈ c.words) :
    UsizeAt st.data.dmem (off (g j) o) (v.eval (c.envAt k g st.data)).toNat :=
  usizeAt_of_bytes fun i hi => by
    have := hA.m.known _ hw i hi
    rw [Env.base_eq (R.regions_some hr : (c.regions g)[r]? = some (g j, n))] at this
    rw [off, addr_add]
    exact this

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A dispatch's cut's dirty ranges past the frame** (`IN_TASK`'s byte, region 24; the pool's,
region 25 at ghost 69): `IN_TASK`'s byte or a `Pool` byte. -/
theorem dirty_pool (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {A : Cut2}
    (hA25 : A.rs[25]? = some (69, 640)) (hAd : A.dirty.tail = [(24, 0, 1), (25, 0, 640)])
    (hA24 : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) {g : Nat → BitVec 64} (h69 : g 69 = pool)
    (hgt : g taskG = sc.tbs 0 + dtpoff) {d : MachineData} {x : BitVec 64}
    (hx : InLim (A.envAt k g d) A.dirty.tail x) : x = sc.tbs 0 + dtpoff ∨ InRange pool poolBytes x := by
  rw [hAd] at hx
  rcases ProverAsm.Transcript.X64Tier.inLim_cons hx with h | h
  · obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := h
    obtain rfl := List.mem_singleton.mp hq
    change (A.regions g)[24]? = some (b, sz) at hrb
    rw [hA24] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    exact .inl (hgt ▸ BitVec.eq_of_toNat_eq (by dsimp only at h1 h2; omega))
  · exact .inr (pool_inRange hpre hA25 h69 le_rfl h).1

/-- **A byte no call of the function may write** (as `E.rodataIn`'s constants): off the entry's
stack, none of the runtime's or the pool's, data memory, no argument's or worker's scratch's, and
in none of the cut's dirty ranges past the frame (`hdt`): at the cut as at the entry
(`At2.frame`). -/
theorem entry_keep (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {x : BitVec 64} (hns : ¬scratchRet m0 S x) (hno : ¬σ0.own x) (hmap : (m0.dmem.get? x).isSome)
    (hnp : ¬PoolMem pool wp T m0.dmem x) (hna : ¬InRegions (a.regions m0) x)
    (hnsc : ¬InRegions (sc.regions T) x) (hdt : ¬InLim (A.envAt k g st.data) A.dirty.tail x) :
    st.data.dmem.get? x = m0.dmem.get? x := by
  have hsc : ¬scratch m0 S x := fun h => hns (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  obtain ⟨dt, hd⟩ := hAs.dirty
  refine hA.frame x fun hR => ?_
  rcases hR with h | h | h | h
  · rw [hd] at h
    rcases ProverAsm.Transcript.X64Tier.inLim_cons h with h | h
    · exact hns (E.stackLim_scratch hpre hS hAs hA.fixed hA.p.1 (lim := [(0, 0, 48)]) (by decide) h)
    · exact hdt (by rw [hd]; exact h)
  · rcases h with (h | h | h | h | h) | h
    · exact hsc h
    · exact hno h
    · rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap
    · exact hnp h
    · rcases h with ⟨j, hj, h⟩ | h | h
      · rcases h with h | h
        · exact hnsc ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self ..⟩, h⟩
        · exact hnsc ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
            List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩, h⟩
      · exact hno h
      · rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap
    · exact hna h
  · rcases h with h | h | h | h | h
    · exact hno h
    · exact hns (show scratchRet m0 S _ from Nat.lt_of_lt_of_le h (by omega))
    · exact hna (freed_regions h)
    · exact hnsc (blocks_regions h)
    · exact hnp (ParkerW.poolMem hpre.2.2.2.1.2.1 h)
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap

/-- **A byte of `next_level`'s vtable** (`nlVt`): off the entry's stack, none of the runtime's or
the pool's, data memory, no argument's, worker's scratch's or `IN_TASK`'s (`Regions`, `RodataSafe`,
`ScratchPre`). -/
theorem nlVt_not (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {i : Nat}
    (hi : i < vtableCall + 8) :
    ¬scratchRet m0 S (nlVt.1 + BitVec.ofNat 64 i) ∧ ¬σ0.own (nlVt.1 + BitVec.ofNat 64 i) ∧
      (m0.dmem.get? (nlVt.1 + BitVec.ofNat 64 i)).isSome ∧ ¬PoolMem pool wp T m0.dmem (nlVt.1 + BitVec.ofNat 64 i) ∧
      ¬InRegions (a.regions m0) (nlVt.1 + BitVec.ofNat 64 i) ∧ ¬InRegions (sc.regions T) (nlVt.1 + BitVec.ofNat 64 i) ∧
      nlVt.1 + BitVec.ofNat 64 i ≠ sc.tbs 0 + dtpoff := by
  have hR : nlVt ∈ (TranscriptTier.rcAddr, TranscriptTier.rcSize) :: vtableRegions (dispatchVtables gkrVtables) :=
    List.mem_cons_of_mem _ nlVt_mem
  have hrs : nlVt ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tlsIndex] ++
      (TranscriptTier.rcAddr, TranscriptTier.rcSize) :: vtableRegions (dispatchVtables gkrVtables) :=
    List.mem_append_right _ hR
  have hregs := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨hnw, hst⟩, hown, -⟩ := hregs.1 _ hrs
  have hsafe := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1 nlVt
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ nlVt_mem)))
  have hin : InRange nlVt.1 nlVt.2 (nlVt.1 + BitVec.ofNat 64 i) := inRange_add_self hi
  have hap : ∀ r ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tlsIndex],
      ¬InRange r.1 r.2 (nlVt.1 + BitVec.ofNat 64 i) := fun r hr hx =>
    not_both (hregs.1 r (List.mem_append_left _ hr)).1.1 hnw ((List.pairwise_append.mp hregs.2).2.2 r hr _ hR) hx hin
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  refine ⟨fun h => ProverAsm.Commit.X64.not_inRange_of_apart' hst hnw ?_ hin h, hown i hi, hsafe.1 i hi,
    (hsafe.2 i hi).2, fun ⟨r, hr, hx⟩ => hap r (List.mem_append_left _ (List.mem_append_left _ hr)) hx,
    fun h => hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h ⟨_, List.mem_append_left _ hrs, hin⟩, fun e => ?_⟩
  · unfold NoWrap
    rw [rsp_sub_toNat hs le_rfl]
    omega
  · exact hap _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
      (by rw [e]; unfold InRange; simp)

/-- **`next_level`'s vtable's `call` slot holds its trampoline** at a dispatch's cut (`VtablesAt` at
the entry, `entry_keep`: its bytes in none of the cut's dirty ranges, `dirty_pool`). -/
theorem nlVt_slot (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) (hA25 : A.rs[25]? = some (69, 640)) (hAd : A.dirty.tail = [(24, 0, 1), (25, 0, 640)])
    (hA24 : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    (h69 : g 69 = pool) (hgt : g taskG = sc.tbs 0 + dtpoff) :
    VtableSlotAt st.data.dmem nlVt.1 vtableCall (Kraken.label! tramp5) := by
  obtain ⟨hw, hnw⟩ := hpre.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _ nlVt_gkr)
  refine ⟨WordAt.of_agree hw fun i hi => ?_, hnw⟩
  obtain ⟨hns, hno, hmap, hnp, hna, hnsc, hnt⟩ := nlVt_not hpre (i := vtableCall + i) (by omega)
  rw [← addr_add nlVt.1 vtableCall i] at hns hno hmap hnp hna hnsc hnt
  refine entry_keep hpre hS hAs hA hns hno hmap hnp hna hnsc fun h => ?_
  rcases dirty_pool hpre hA25 hAd hA24 h69 hgt h with h | h
  · exact hnt h
  · exact hnp (.inl h)

/-- **A block `BL` reads** (`OldRd`), at a cut's runtime facts (`RtBP`) and `layers`' block
(`Built`): its bytes memory a call may change at the entry, a block it may free, or an argument's. -/
theorem OldRd.heapy {t : Nat}
    {Pl : RtState → DataMem → Prop} {σ : RtState} {g : Nat → BitVec 64} {d : MachineData}
    (hB : RtBP rt S σ0 m0 T sc a t Pl σ g d) {P : Array LeanVM.Parameters.E} {level : Nat}
    (hbl : Built σ0 m0 T sc.lines a σ d P a.D level (g 44)) {b : BitVec 64 × Nat} (h : OldRd a t g d b)
    {x : BitVec 64} (hx : InRange b.1 b.2 x) :
    (RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) ∨ InRegions (a.regions m0) x := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
  rcases h with ⟨t', -, hb⟩ | hb | ⟨t', hne, rfl⟩ | ⟨t', ht, hb⟩ | rfl | ⟨j, hj, c, q, h0, h8, rfl⟩
  · exact .inl (.inr (taken_freed ⟨b, List.mem_flatMap.mpr ⟨t', List.mem_finRange _, hb⟩, hx⟩))
  · exact .inr ⟨b, by simp [ProductsArgs.regions, PsArgs.regions, hb], hx⟩
  · rcases hB.clones t' with ⟨h1, -⟩ | ⟨-, -, ⟨-, -, hn⟩, -⟩
    · exact absurd h1 hne
    · exact .inl (.inl ((hn i hi).1.elim (fun h => .inl h) fun h => .inr (.inl h)))
  · obtain ⟨ls, hL, -⟩ := hB.layers t' ht
    exact .inl (R.LayersAt.blk hL hb hi).1
  · exact .inl ((hbl.2.1.2.2 i hi).1.imp_right taken_freed)
  · obtain ⟨l, ⟨cap, q', u0, u8, -, -, -, hblk⟩, -⟩ := hbl.2.2 j hj
    obtain rfl := UsizeAt.unique h0 u0
    obtain rfl : q = q' := BitVec.eq_of_toNat_eq (UsizeAt.unique h8 u8)
    rcases hblk with h0' | ⟨-, hn | ht⟩
    · subst h0'
      exact absurd hi (by simp)
    · exact .inl ((hn.2.2 i hi).1.imp_right taken_freed)
    · exact .inl (.inr (taken_freed ⟨_, ht, hx⟩))

/-- **A `Pool` byte is in no block `BL` reads** (`OldRd.heapy`, `pool_free`). -/
theorem OldRd.not_pool (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {Pl : RtState → DataMem → Prop} {σ : RtState} {g : Nat → BitVec 64} {d : MachineData}
    (hB : RtBP rt S σ0 m0 T sc a t Pl σ g d) {P : Array LeanVM.Parameters.E} {level : Nat}
    (hbl : Built σ0 m0 T sc.lines a σ d P a.D level (g 44)) {b : BitVec 64 × Nat} (h : OldRd a t g d b)
    {x : BitVec 64} (hp : InRange pool poolBytes x) : ¬InRange b.1 b.2 x := fun hx => by
  have ho := pool_free hpre hp
  rcases OldRd.heapy hB hbl h hx with h | ⟨r, hr, hxr⟩
  · exact ho.not_heap h
  · exact ho.2.2.1 ⟨r, List.mem_append_left _ hr, hxr⟩

/-- `drain`'s call's writes past the stack: the counter (`Pool::counter`, 8 bytes at 128). -/
theorem counter_inLim (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {A : Cut2}
    (hA25 : A.rs[25]? = some (69, 640)) {g : Nat → BitVec 64} (h69 : g 69 = pool) {d : MachineData}
    {x : BitVec 64} (hx : InRange (pool + BitVec.ofNat 64 poolCounter) 8 x) :
    InLim (A.envAt k g d) [(o0, 128, 136)] x := by
  obtain ⟨h1, h2⟩ := sub_off (o := 128) (by decide) hx
  have hnw : pool.toNat + 640 ≤ 2 ^ 64 := hpre.2.2.2.1.2.1.2.2.2.1
  have e := ProverX64V3Clmul.Runtime.addr_of_sub' pool x
  have hx' : x.toNat = pool.toNat + (x - pool).toNat := by
    conv_lhs => rw [← e]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := (x - pool).toNat) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨_, List.mem_singleton_self _, g 69, 640, pool_region hA25 g, by rw [h69]; dsimp only; omega,
    by rw [h69]; dsimp only; omega⟩

/-- **`drain`'s call** (`c782`'s leaf, back at `c787`): `next_site` (`DrainSpecRaceFree`,
`NextLevelJobSpec`) on the job `c748` published (`pubW`, `JobAt` with `next_level`'s vtable's slot,
`nlVt_slot`), the dispatch's view of the current level (`disp_view`); after it `next`'s block holds
the level's products (`NextPost.esAt`), the pool still between the publication and the join
(`PoolMid.dispatch`: `drain` writes only the counter, at `PubOff`), the runtime at `σ'`
(`RtBP.rtCallF`, `XN.rtCallF`: the bytes it is given, the old lines, the counter and `next`'s, miss
the blocks `BL` reads). The runtime keeps every block `BL` tracks and `next`'s, which are no
worker's current lines (`hln`, `hln0`, as `c704_c723`'s); the dispatcher's `WORKER_ID` below `T`
(`hw0`); `next`'s block ends below `2^64` (`hend`); the constants apart from the GOT slots
(`hgot`). -/
theorem c782_c787 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + drainFrame + 3200 ≤ S) (hpw : Apart pool poolBytes wp (workerBytes * T))
    (hpk : ParkerApart pool wp T m0.dmem) (hdr : DrainSpecRaceFree rt Sr cell sc.off)
    (hjob : NextLevelJobSpec rt Sr sc.off cell) (hgot : ∀ r ∈ tableRegions productsRodata, GotApart r.1 r.2)
    (t : Fin 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c782 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T dtpoff sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (XP σ0 m0 T sc.lines a t pool) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c782 t.val).i (c782 t.val).S).getD [])
    (hstop : l.stop = .call "_RNvCsbEINLP2WzYj_8parallel5drain" 787) {st1 : MachineState}
    (hm : Match ((c782 t.val).envAt k g st.data) l.S st1.data)
    (hpc : Stop.Ok ((c782 t.val).envAt k g st.data) k st1
      (.call "_RNvCsbEINLP2WzYj_8parallel5drain" (c787 t.val).i))
    (hend : (g 60).toNat + 24 * ((g 62).toNat / 4) < 2 ^ 64)
    (hw0 : ∃ w0, WordAt st1.data.dmem cell 8 w0 ∧ w0 < T)
    (hln : ∀ i < T, ∀ cap q, WordAt st1.data.dmem (scratchCell (sc.tbs i) sc.off + 8#64) 8 cap →
      WordAt st1.data.dmem (scratchCell (sc.tbs i) sc.off + 16#64) 8 q.toNat → 0 < cap →
      ¬(OldBlk σ0 T sc.lines a t.val g st1.data (lineBlock (q, cap)) ∨ lineBlock (q, cap) = nextB g))
    (hln0 : ∀ i < T, ∀ q, WordAt st1.data.dmem (scratchCell (sc.tbs i) sc.off + 8#64) 8 0 →
      WordAt st1.data.dmem (scratchCell (sc.tbs i) sc.off + 16#64) 8 q.toNat →
      ¬OldBlk σ0 T sc.lines a t.val g st1.data (lineBlock (q, 0))) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c787 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T dtpoff sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
        (X787 σ0 m0 T sc.lines a t pool) g d)
      (gC [] [] [] ((c782 t.val).envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  have hb := hA.p.1
  have hpb := hA.p.2
  have hAs : Std (c782 t.val) := cB_std
  have hBs : Std (c787 t.val) := cB_std
  let env := (c782 t.val).envAt k g st.data
  have hlo := hb.loc
  have hpa := hpre.2.2.2.1.2.1
  have hall := okPool t.val t.isLt
  simp only [Bool.and_eq_true] at hall
  have hok' := List.all_eq_true.mp hall.1.1.2 l hl
  simp only [ok782L] at hok'
  rw [hstop] at hok'
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok'
  obtain ⟨⟨hok, hrsp⟩, hrdi⟩ := hok'
  have hSd : Sr + drainFrame + 3200 ≤ S := hSr
  have hSr' : Sr + 3200 ≤ S := by unfold drainFrame at hSr; omega
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf (E.writes_of_call hok)
  have hR1 : ∀ x, InLim env [(9, 0, 8)] x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hA.fixed hb (by decide) h
  have hb1 : Base m0 g st1.data := Base.next (fun _ _ => rfl) hb (hm.df.trans hb.df)
  have hl := hlo
  have := (rspOf m0).isLt
  have := hl.2.1
  have := hl.2.2
  have := (pre_stack hpre).1
  /- the cut's facts at the call -/
  obtain ⟨σ, hB0, hxp0⟩ := hpb.rt
  have h69 : g 69 = pool := hxp0.2
  have hpb1 : PBP rt S σ0 m0 T dtpoff sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff)
      (XP σ0 m0 T sc.lines a t pool) g st1.data :=
    hpb.frameF hpre hb1 (fun _ _ => rfl) hso1 hk1 (fun x h => .inl (hR1 x h))
      fun σ hB hy => ⟨PoolPub.write hpre hpw hpk hB.pool hk1 hso1 (fun x h => .inl (hR1 x h)),
        XP.frameF hpre hB hy (fun _ _ => rfl) hso1 hk1 (fun x h => .inl (hR1 x h))⟩
  have hdirty : ∀ x, InLim env (c782 t.val).dirty.tail x → x = sc.tbs 0 + dtpoff ∨ InRange pool poolBytes x :=
    fun x h => dirty_pool hpre rfl rfl (fun g => R.cut3_task g) h69 hpb.task h
  /- the dispatch's view of the current level -/
  obtain ⟨cur, hlen, hst, hnok, hinv0, hheap⟩ := disp_view hpre hS hAs hA (fun σ h => h.1.xn)
    (fun w hw => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw)))))))
    (by have := hxp0.1.big; omega) hend fun x hx hro => by
      rcases hdirty x hx with rfl | hp
      · exact rodata_task hpre hro
      · exact (E.rodata_not hpre hro).2.2.2.1 (.inl hp)
  let y := dispView (g 24) (g 60) (cur.length / 4) (g 61) cur.length
  obtain ⟨σ, hB, hxp⟩ := hpb1.rt
  have hrt := hB.rt
  have hla := hrt.2.1.1
  have hxn := hxp.1.xn
  have hbig := hxp.1.big
  have hmid := hB.pool.1
  obtain ⟨L, hts, hLi⟩ := hmid.lines
  have hnb := hxn.next
  simp only [NextBlk] at hnb
  /- the current level's buffer, a block `BL` tracks -/
  have hlvD : (g 58).toNat ≤ a.D := by have := hxn.loop.next; have := hxn.loop.le; omega
  obtain ⟨lv, ⟨capc, qc, u0, u8, u16, hle, -, hblk⟩, -⟩ := hxn.loop.built.2.2 _ hlvD
  obtain rfl : qc = g 61 := BitVec.eq_of_toNat_eq (UsizeAt.unique u8 hxn.cur.1)
  have hlv : lv.length = (g 62).toNat := UsizeAt.unique u16 hxn.cur.2.1
  have hOc : OldBlk σ0 T sc.lines a t.val g st1.data (g 61, 24 * capc) :=
    .inr (.inr (.inr (.inr (.inr (.inr ⟨_, hlvD, capc, g 61, u0, u8, rfl⟩)))))
  have hlvc : (g 61, 24 * capc) ∈ σ.live := by
    rcases hblk with h0 | ⟨h, -⟩
    · omega
    · exact h
  /- the blocks `BL` tracks and `next`'s are no worker's current lines -/
  have hne : ∀ b, (OldBlk σ0 T sc.lines a t.val g st1.data b ∨ b = nextB g) → ∀ i < T, b ≠ lineBlock (L i) := by
    intro b hb' i hi e
    obtain ⟨-, w8, w16, -⟩ := (hts i hi).1
    subst e
    by_cases h0 : (L i).2 = 0
    · have eL : L i = ((L i).1, 0) := Prod.ext rfl h0
      rcases hb' with hb' | hb'
      · rw [eL] at hb'
        exact hln0 i hi (L i).1 (h0 ▸ w8) w16 hb'
      · have := congrArg Prod.snd hb'
        simp only [lineBlock, h0, Nat.mul_zero] at this
        omega
    · exact hln i hi (L i).2 (L i).1 w8 w16 (Nat.pos_of_ne_zero h0) hb'
  have hne' : ∀ b, (OldBlk σ0 T sc.lines a t.val g st1.data b ∨ b = nextB g) → ∀ i < T, 0 < (L i).2 →
      b ≠ lineBlock (L i) := fun b hb' i hi _ => hne b hb' i hi
  /- `drain`'s precondition -/
  have hrdi' : reg st1.data .rdi = pool := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    exact h69
  have hcallee : ∀ p, scratchRet st1.data (Sr + drainFrame) p → scratchRet m0 S p ∧ p.toNat < (g 24).toNat :=
    fun p hp => ⟨(callee_stack hpre hSd hlo hr hp).1, callee_below hpre hSd hlo hr hp⟩
  have hJ : ∀ p, NextJ y (InRange (g 61) (24 * cur.length)) p →
      (RtMem σ0 T sc.lines m0.dmem p ∨ InRegions (freedB a) p) ∨
        ((g 24).toNat + 992 ≤ p.toNat ∧ p.toNat < (g 24).toNat + 2952) ∨ RodataBytes p := by
    rintro p ((hd | ⟨wd, hwd, hin⟩) | hro | hin)
    · exact .inl (hheap p (.inr hd))
    · exact .inr (.inl (view_word hl hwd hin))
    · exact .inr (.inr hro)
    · exact .inl (hheap p (.inl hin))
  have hinv : NextInv y (g 61) cur (InRange (g 61) (24 * cur.length)) st1.data.dmem := by
    refine NextInv.keep hinv0 hk1 hso1 fun p hp hj => ?_
    have hlt : p.toNat < (g 24).toNat := by
      obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := hp
      obtain rfl := List.mem_singleton.mp hq
      have e9 : env.regions[9]? = some (g 25, 8) := R.regions_some rfl
      change env.regions[9]? = some (b, sz) at hrb
      rw [e9] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      have hr25 : (g 25).toNat = (g 24).toNat - 8 := by rw [hb.ret, toNat_sub_ofNat (by omega)]
      simp only at h1 h2
      omega
    rcases hJ p hj with h | h | h
    · exact rtMemT_not_stack hpre h (hR1 p hp)
    · omega
    · exact (E.rodata_not hpre h).1 (hR1 p hp)
  have hoff : ∀ p, NextJ y (InRange (g 61) (24 * cur.length)) p ∨ scratchRet st1.data (Sr + drainFrame) p →
      OffRt σ T sc.tbs sc.off L p := by
    rintro p (((hd | ⟨wd, hwd, hin⟩) | hro | hin) | hsr)
    · exact offRt_live hpre hrt hts hnb.1 (hne' _ (.inr rfl))
        (inRange_mono (b := g 60) (n := 24 * (cur.length / 4)) hd (by omega)) (hheap p (.inr hd))
    · exact offRt_stack hpre hrt hLi ((scratchRet_iff (pre_stack hpre)).mpr (by
        have := view_word hlo hwd hin
        omega))
    · exact offRt_rodata hpre hrt hLi hgot hro
    · exact offRt_live hpre hrt hts hlvc (hne' _ (.inl hOc))
        (inRange_mono (b := g 61) (n := 24 * cur.length) hin (by omega)) (hheap p (.inl hin))
    · exact offRt_stack hpre hrt hLi (hcallee p hsr).1
  have hcell : ∀ i < 8, ¬y.Dst (cell + BitVec.ofNat 64 i) := fun i hi hd =>
    R.heap_not_pool hpre (hheap _ (.inr hd)) (.inr (.inr (.inr (.inl (inRange_add_self hi)))))
  have hsep : ∀ p, scratchRet st1.data (Sr + drainFrame) p → ¬NextJ y (InRange (g 61) (24 * cur.length)) p :=
    fun p hp hj => by
      obtain ⟨hs0, hlt⟩ := hcallee p hp
      rcases hJ p hj with h | h | h
      · exact rtMemT_not_stack hpre h hs0
      · omega
      · exact (E.rodata_not hpre h).1 hs0
  /- the job published: `Pool::job`'s words and the counter (`pubW`), the vtable's slot -/
  obtain ⟨w0, hw, hwT⟩ := hw0
  obtain ⟨d0, ⟨htop, -, -⟩, -, -, hstat, -⟩ := id hmid
  have hpw782 : ∀ w ∈ pubW, w ∈ (c782 t.val).words := fun w hw => List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hw))))
  have poolW : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 640 → (⟨o0, o, 8, v⟩ : Write) ∈ pubW →
      WordAt st1.data.dmem (pool + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun {o v} ho hw' => by
    have hu := known_usizeR hA (r := o0) (j := 69) (n := 640) rfl (hpw782 _ hw')
    rw [h69] at hu
    refine (wordAt_of_usizeAt hu).of_agree fun i hi => hso1 _ fun h => PoolFoot.not_stack hpre (hR1 _ h) (.inl ?_)
    rw [show off pool o = pool + BitVec.ofNat 64 o from rfl, addr_add]
    exact inRange_add_self (by unfold poolBytes; omega)
  have h8 : (c782 t.val).rs[8]? = some (24, 3072) := by
    obtain ⟨t', ht⟩ := hAs.rs
    rw [ht]
    rfl
  have eb : env.base 8 = g 24 := Env.base_eq (R.regions_some h8)
  have hdata : WordAt st1.data.dmem (pool + BitVec.ofNat 64 poolJob) 8 (off (g 24) 992).toNat := by
    have := poolW (o := 512) (v := .ptr 8 992) (by decide) (List.mem_append_left _ (List.mem_cons_self ..))
    rwa [show (Sym.ptr 8 992).eval env = off (g 24) 992 by
      show env.base 8 + BitVec.ofInt 64 992 = off (g 24) 992
      rw [eb]
      rfl] at this
  have hvt : WordAt st1.data.dmem (pool + BitVec.ofNat 64 (poolJob + 8)) 8 nlVt.1.toNat :=
    poolW (o := 520) (v := .label nextLevelVtableLabel) (by decide)
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have htasks : WordAt st1.data.dmem (pool + BitVec.ofNat 64 (poolJob + 16)) 8 y.tasks := by
    have := poolW (o := 528) (v := tasksS) (by decide)
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    rwa [tasksS_toNat env (by show (g 62).toNat < 2 ^ 63; have := hnok.small; omega),
      show ((env.vars 62).toNat / 4 + 511) / 512 = y.tasks by
        simp only [ChunksView.tasks, y, dispView]
        show _ = (cur.length / 4 + 512 - 1) / 512
        rw [hlen]
        rfl] at this
  have hcnt : WordAt st1.data.dmem (pool + BitVec.ofNat 64 poolCounter) 8 0 :=
    poolW (o := 128) (v := .lit 0) (by decide)
      (List.mem_append_right _ (List.mem_cons_self ..))
  have hslot : VtableSlotAt st1.data.dmem nlVt.1 vtableCall (Kraken.label! (trampoline 5)) := by
    obtain ⟨hw', hnw'⟩ := nlVt_slot hpre hS hAs rfl rfl (fun g => R.cut3_task g) hA h69 hpb.task
    refine ⟨hw'.of_agree fun i hi => hso1 _ fun h => ?_, hnw'⟩
    have := (nlVt_not hpre (pool := pool) (wp := wp) (i := vtableCall + i) (by omega)).1
    rw [← addr_add nlVt.1 vtableCall i] at this
    exact this (hR1 _ h)
  have hd0 : off (g 24) 992 ≠ 0 := fun e => by
    have := congrArg BitVec.toNat e
    rw [loc_off hl (by decide)] at this
    simp at this
  have hdpre : DrainPre Sr T (nextJob y nlVt.1) cell 0 w0 st1.data := by
    dsimp only [DrainPre]
    rw [hrdi']
    refine ⟨callee_stackOk hpre hSd hlo hr hk0, ?_,
      ProverX64V3Clmul.Runtime.TopologyAt.of_agree htop fun _ hi =>
        hstat _ (.inr (.inl (.inl (ProverAsm.Commit.X64.inRange_add _ hi)))),
      hpre.2.2.2.1.2.1.2.2.2.1, hcnt, ⟨hd0, hdata, hvt, htasks, hslot⟩, hw, hwT, hm.df.trans hb.df⟩
    rw [hr, toNat_sub_ofNat (by omega)]
    have := hl.1
    omega
  /- the call -/
  have hcp : ∀ x, InRange (pool + BitVec.ofNat 64 poolCounter) 8 x → InRange pool poolBytes x := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    rw [addr_add]
    exact inRange_add_self (by unfold poolBytes poolCounter; omega)
  refine pcallS hpre hS hAs hBs hA hm hpc (Stp := AtStop)
    (Qc := fun m d => NextPost y cur (DrainFrame Sr σ T L) m d ∧ ∃ σ' L', RtStep rt T sc.tbs sc.off σ L σ' L' m d)
    (fun m hm' => next_site hdr hjob hnok hcell (vt := nlVt.1) m hm') ⟨hdpre, hinv, RtAtM.rtAt hrt, hts, hoff, hsep⟩
    (σ := []) (res := []) (p := 26) (lim := [(9, 0, 8)]) (clim := [(o0, 128, 136)]) hok (by decide) (by decide)
    (fun q hq => ?_)
    (Rc := fun x => RtFoot σ (Sr + drainFrame) st1.data x ∨ ((∃ i < T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 x) ∨
      InRange (g 60) (24 * (cur.length / 4)) x))
    (Q' := PBP rt S σ0 m0 T dtpoff sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff) (X787 σ0 m0 T sc.lines a t pool))
    fun st2 hq => ?_
  · have hBt : (24, 0, 1) ∈ (c787 t.val).dirty := List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have hBd : (25, 0, 640) ∈ (c787 t.val).dirty := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [show (c782 t.val).dirty.tail = [(24, 0, 1), (25, 0, 640)] from rfl, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inr fun x h st2 => .inl (R.task_dirty (R.cut3_task g) (R.cut3_task _) hBt rfl h)
    · exact .inr fun x h st2 => .inl (pool_dirty rfl rfl hBd rfl le_rfl h)
    · exact .inl rfl
    · exact .inr fun x h st2 => .inl (pool_dirty rfl rfl hBd rfl (by decide) h)
  /- after the call -/
  obtain ⟨hnp, σ', L', hstep⟩ := hq
  have hsv : Saved st1.data st2.data := hnp.2.1
  have hdf2 : st2.data.df = false := hnp.2.2
  have hso2 : SameOutside st1.data.dmem st2.data.dmem (fun p => scratch st1.data (Sr + drainFrame) p ∨
      RtMem σ T L st1.data.dmem p ∨ (InRange (pool + BitVec.ofNat 64 poolCounter) 8 p ∨
        InRange (g 60) (24 * (cur.length / 4)) p)) := fun p hp => by
    classical
    rw [hnp.1 p fun h => hp (by
      rcases h with h | h | h
      · exact .inl h
      · rw [hrdi'] at h
        exact .inr (.inr (.inl h))
      · exact .inr (.inl h))]
    exact ite_eq_right_iff.mpr fun h => absurd (.inr (.inr (.inr h))) hp
  have hpost := RtStep.rtPost hstep hsv hso2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  /- the bytes the call is given: the old lines, the counter, `next`'s -/
  have hE : ∀ x, ((∃ i < T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 x) ∨
      InRange (g 60) (24 * (cur.length / 4)) x) → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x := by
    rintro x (hx | hx)
    · exact RtMem.entry hrt hLi hk0 (.inr (.inr hx))
    · exact hheap x (.inr hx)
  have hpoolR : ∀ i < 640, ¬RtFoot σ (Sr + drainFrame) st1.data (pool + BitVec.ofNat 64 i) ∧
      ¬scratchRet m0 S (pool + BitVec.ofNat 64 i) ∧
      ¬((∃ j < T, InRange (lineBlock (L j)).1 (lineBlock (L j)).2 (pool + BitVec.ofNat 64 i)) ∨
        InRange (g 60) (24 * (cur.length / 4)) (pool + BitVec.ofNat 64 i)) := fun i hi => by
    have hin : InRange pool poolBytes (pool + BitVec.ofNat 64 i) := inRange_add_self hi
    have ho := pool_free hpre hin
    have hns : ¬scratchRet m0 S (pool + BitVec.ofNat 64 i) := fun h => PoolFoot.not_stack hpre h (.inl hin)
    refine ⟨fun h => ?_, hns, fun h => ho.not_heap (hE _ h)⟩
    rcases h with h | h | h
    · exact ho.not_heap (hrt.2.2 _ h)
    · exact hns (callee_stack hpre hSd hlo hr (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).1
    · have := hk0 _ (poolFoot_mapped hpre.2.2.2.1 (.inl hin))
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hreg25 : ∀ r, 25 ≤ r → ∀ b n, env.regions[r]? = some (b, n) → b = pool ∧ n = 640 := fun r hr b n hbr => by
    have hlt : r < 26 := (show (c782 t.val).rs.length = 26 from rfl) ▸ R.regions_lt hbr
    obtain rfl : r = 25 := by omega
    change ((c782 t.val).regions g)[25]? = some (b, n) at hbr
    rw [pool_region rfl g] at hbr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
    exact ⟨h69, rfl⟩
  have hAborn : ∀ r ∈ (c782 t.val).born, r = 8 ∨ r = 9 ∨ 25 ≤ r := fun r hr => by
    simp [c782, dispC, cB, cut3, cut2] at hr; omega
  have hap := rt_apart hpre hS hSd hAs hAborn (R.cut3_task g) hA hpb.task hk1 hr hrt
    fun r hr b n hbr i hi => by
      obtain ⟨rfl, rfl⟩ := hreg25 r hr b n hbr
      exact ⟨(hpoolR i hi).1, (hpoolR i hi).2.1⟩
  obtain ⟨hce, hrt2⟩ := rt_callEffE hpre hSd hA hm hr (List.Subset.refl _) hrt hpost hE (clim := [(o0, 128, 136)])
    (fun x h => by
      rcases h with h | h | h
      · exact .inr (.inl h)
      · exact .inl (counter_inLim hpre rfl h69 h)
      · exact .inr (.inr h))
    (fun x _ ho => RtMem.entry hrt hLi hk0 (hstep.2.2.2.2.1 x ho))
    (fun r b n hbr i hi h => h.elim (hap r b n hbr i hi) fun hg => by
      rcases Nat.lt_or_ge r 25 with hr25 | hr25
      · exact R.heap_apart hpre hS hAs hAborn (R.cut3_task g) hA hpb.task hr25 hbr hi (hE _ hg)
      · obtain ⟨rfl, rfl⟩ := hreg25 r hr25 b n hbr
        exact (hpoolR i hi).2.2 hg)
    (B := c787 t.val) (p := 26) (g' := gC [] [] [] env st2.data)
  /- the blocks kept, the bytes given apart from those `BL` reads -/
  have hkl : ∀ b ∈ σ.live, (OldBlk σ0 T sc.lines a t.val g st1.data b ∨ b = nextB g) → b ∈ σ'.live :=
    fun b hb' hO => hstep.2.2.2.1 b hb' (hne b hO)
  have hG : ∀ x, ((∃ i < T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 x) ∨
      (InRange (pool + BitVec.ofNat 64 poolCounter) 8 x ∨ InRange (g 60) (24 * (cur.length / 4)) x)) →
      ∀ b ∈ σ.live, OldRd a t.val g st1.data b → ¬InRange b.1 b.2 x := by
    rintro x (⟨i, hi, hx⟩ | hx | hx) b hb' hO hin
    · by_cases h0 : (L i).2 = 0
      · unfold InRange lineBlock at hx
        simp only [h0, Nat.mul_zero] at hx
        exact Nat.not_lt_zero _ hx
      · exact apart_live hla hb' ((hts i hi).2.1 (Nat.pos_of_ne_zero h0)) (hne b (.inl (.inr hO)) i hi) hin hx
    · exact OldRd.not_pool hpre hB hxn.loop.built hO (hcp x hx) hin
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
      exact hnb.2.2.2.2 b (.inr hO) j (by omega) hin
  have hGa : ∀ x, ((∃ i < T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 x) ∨
      (InRange (pool + BitVec.ofNat 64 poolCounter) 8 x ∨ InRange (g 60) (24 * (cur.length / 4)) x)) →
      ¬(InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x) ∧
        ¬InRange (reg m0 .rsi) (3 * leavesBytes) x := by
    rintro x (hx | hx | hx)
    · exact ⟨fun h => R.psRc_not_heap hpre h (hE x (.inl hx)), heap_not_leaves hpre (hE x (.inl hx))⟩
    · have ho := (pool_free hpre (hcp x hx)).2.2.1
      exact ⟨fun h => ho (h.elim (fun h => ⟨_, List.mem_append_left _ R.ps_mem, h⟩)
          fun h => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩),
        fun h => ho ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), h⟩⟩
    · exact ⟨fun h => R.psRc_not_heap hpre h (hE x (.inr hx)), heap_not_leaves hpre (hE x (.inr hx))⟩
  /- the pool still between the publication and the join: `drain` writes the counter, at `PubOff` -/
  have hW : PoolW PubOff T pool wp cell sc (fun p => scratch st1.data (Sr + drainFrame) p ∨
      RtMem σ T L st1.data.dmem p ∨ (InRange (pool + BitVec.ofNat 64 poolCounter) 8 p ∨
        InRange (g 60) (24 * (cur.length / 4)) p)) := fun q hq hf => by
    rcases hq with hq | hq | hq | hq
    · exact (PoolFoot.not_stack hpre (callee_stack hpre hSd hlo hr
        (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _))).1 hf).elim
    · exact (R.heap_not_pool hpre (RtMem.entry hrt hLi hk0 hq) hf).elim
    · obtain ⟨h1, h2⟩ := sub_off (o := poolCounter) (by decide) hq
      unfold poolCounter at h1 h2
      exact ⟨(q - pool).toNat, by unfold poolBytes; omega, .inr (.inl ⟨h1, h2⟩),
        (ProverX64V3Clmul.Runtime.addr_of_sub' pool q).symm⟩
    · exact (R.heap_not_pool hpre (hheap q (.inr hq)) hf).elim
  have hpool : PoolPub σ0 m0 T pool wp cell sc a PubOff σ' st2.data.dmem :=
    ⟨PoolMid.dispatch hpre hpw hrt hk0 hmid hLi hk2 hso2 hW hstep, fun q hq => (hso2 q fun hw' => by
      rcases hw' with h | h | h | h
      · exact PoolFoot.not_stack hpre (callee_stack hpre hSd hlo hr
          (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).1 (.inr (.inl hq))
      · exact R.heap_not_pool hpre (RtMem.entry hrt hLi hk0 h) (.inr (.inl hq))
      · exact pool_not_array hpa hpw (hcp q h) hq
      · exact R.heap_not_pool hpre (hheap q (.inr h)) (.inr (.inl hq))).trans (hB.pool.2 q hq)⟩
  have hB2 := hB.rtCallF hpre hSd hlo hr hk0 hpost (fun b hb' hO => hkl b hb' (.inl hO))
    (fun x hx => ⟨(hGa x hx).1, (hGa x hx).2, hG x hx⟩) hrt2 hpool (fun _ _ => rfl)
  have hxn2 := hxn.rtCallF hpre hSd hlo hr hB hpost (fun b hb' hO => hkl b hb' (.inl hO)) (hkl _ hnb.1 (.inr rfl)) hG
  /- `next`'s block holds the level's products -/
  have hes := NextPost.esAt hnp rfl (by
      have := hnb.2.1.2.1
      unfold NoWrap at this ⊢
      show (g 60).toNat + 24 * (cur.length / 4) ≤ 2 ^ 64
      omega) fun i hi hf => by
    show False
    have hi' : i < 24 * (((g 62).toNat / 4 + (g 84).toNat + 3) / 4 * 4) := by
      change i < 24 * (cur.length / 4) at hi
      omega
    have hh := (hnb.2.1.2.2 i hi').1.imp_right taken_freed
    rcases hf with hf | hf | (hf | hf | ⟨j, hj, hx⟩)
    · exact rtMemT_not_stack hpre hh (callee_stack hpre hSd hlo hr (Nat.lt_of_lt_of_le hf (Nat.le_add_right _ _))).1
    · rw [hrdi'] at hf
      exact (pool_free hpre (hcp _ hf)).not_heap hh
    · exact hla.1 _ hnb.1 i hi' hf
    · have := hnb.2.1.1 i hi'
      change (st1.data.dmem.get? (g 60 + BitVec.ofNat 64 i)).isNone = true at hf
      rw [Option.isNone_iff_eq_none.mp hf] at this
      cases this
    · by_cases h0 : (L j).2 = 0
      · unfold InRange lineBlock at hx
        simp only [h0, Nat.mul_zero] at hx
        exact Nat.not_lt_zero _ hx
      · exact apart_live hla hnb.1 ((hts j hj).2.1 (Nat.pos_of_ne_zero h0)) (hne _ (.inr rfl) j hj)
          (inRange_add_self hi') hx
  have e : gC [] [] [] ((c782 t.val).envAt k g st.data) st2.data = g := funext fun _ => rfl
  refine ⟨hce, fresh2_none (Nat.le_of_eq (rfl : (c787 t.val).rs.length = 26)), fun q hq => ?_,
    dispC_noBounds (c := c787 t.val) (List.drop_eq_nil_of_le (by simp [c787, dispC, cB, cut3, cut2, alignB, constAl, consts_length])), hdf2, ?_⟩
  · change q ∈ [((.var 69 : Sym), 25, (0 : Int))] at hq
    rw [List.mem_singleton] at hq
    subst hq
    exact alias69 rfl _ _
  rw [e]
  exact ⟨Base.next (fun _ _ => rfl) hb hdf2, hpb.ones, hpb.D, hpb.D64, hpb.task, σ', hB2,
    ⟨⟨hxn2, hxp.1.big, hxp.1.len⟩, h69⟩, cur, hlen, hst, hes⟩

end

end

end ProverAsm.Bus.X64.Products.BL
