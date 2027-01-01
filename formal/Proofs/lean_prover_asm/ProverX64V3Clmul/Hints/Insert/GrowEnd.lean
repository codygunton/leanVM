module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Insert.GrowLoop
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Index::insert` past half full, and `Index::insert` (x86-64)

After the re-insertion loop (`107`, `kC`) the code frees the old slots (back at `112`, `gC`),
reloads the slot count and `k`, and probes the growth `Index.regrow t n` (`115`, `tC`) as with room
for the key (`probe_spec`).

- `PG`: at `112`, the growth at the `Index` in the new blocks, the old ones given back.
- `kfree_edge`: from `107` to `112`. `to_tC`: a leaf at the probe's start, the table `tc` in blocks
  `hc'`. `grow_probe_edge`: from `112` to `115`. `post_grow`: the probe's return is `InsertPost`.
- `insert_grow`: the run from the entry. `insert_spec`: **`Index::insert` meets its contract**
  (`InsertSpec`). `insert_alloc_spec`: below `2 ^ 58` slots it stops only on an allocation failure.
-/

namespace ProverX64V3Clmul.Hints.Insert

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

set_option Elab.async false

@[expose] public section

/-- At `112`, after the old slots' `free`: the growth `Index.regrow t n` at the `Index` in the
blocks `h'`, live, which came from the runtime's memory, unmapped memory or the old blocks and are
apart from the stack and the `Index`; the old blocks given back. -/
def PG [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (hc : IndexHdr) (t : Index)
    (m0 : MachineData) (h' : IndexHdr) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧
    RtI rt S σ m0 (hc.blocks t.slots.size)
      (LS σ (hc.blocks t.slots.size) (h'.blocks (2 * t.slots.size))) (h'.blocks (2 * t.slots.size))
      d ∧
    IndexAt d.dmem (aOf m0) h' (t.regrow t.slots.size) ∧
    (∀ p, InRegions (h'.blocks (2 * t.slots.size)) p →
      σ.own p ∨ Unm m0 p ∨ InRegions (hc.blocks t.slots.size) p) ∧
    Disjoint (stackRegion m0 (S + insertFrame) :: (aOf m0, indexBytes) ::
      h'.blocks (2 * t.slots.size)) ∧
    BasePre rt S σ hc t m0 ∧ t.slots.size < 2 * (t.len + 1)

end

public section

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ σc : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat} {old : List Region} {Q : RtState → Prop}

/-- **The old slots' `free`**: from `107` to `112` (`PG`). -/
theorem kfree_edge (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) (hSb : C.rt.budget ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) kC (PK C.rt S σ hc t m0) g st) :
    Eventually C.tr (fun st' ↦
      ∃ g', AtI k S σ m0 (hc.blocks t.slots.size) gC (PG C.rt S σ hc t m0 (hN g)) g' st') st := by
  have r := hA.p
  have hB := base5_ghosts hA rfl rfl
  have G := r.gc.geo
  have hN2 := two_le_size r.gc.pre.2.2.2.1
  have h58 := r.n58
  have hIB : indexBytes = 56 := rfl
  have hr0 : (kC.envAt k g st.data).regions[0]? = some (rspOf m0 - 80#64, 88) := by
    rw [← hB.f]; rfl
  have hv37 : (kC.envAt k g st.data).vars 37 = BitVec.ofNat 64 t.slots.size := r.s37
  have hv34 : (kC.envAt k g st.data).vars 34 = hc.slots := r.s34
  refine At2.walkE hC.toOk hp hA (cut_in (c := kC) hC hac r.gc.pre rfl (by decide) (by decide) hB (fun b n h ↦ by cases h)) wK ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  · -- The old slots' capacity is `n`, never `0`.
    exfalso
    have h := hcs.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, hv37, beq_iff_eq, low_W64] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hso := hm.sameOutside_within hA.wf wK_S1_writes
  have gc1 := GC.walk hA r.gc rfl hB (w := 0) (fun b n h ↦ by cases h) hm wK_S1_writes (by decide)
  obtain ⟨σc, ha⟩ := gc1.at
  have hr1 : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 insertFrame := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ wK_S1_rsp]
    show (kC.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi : reg st'.data .rdi = hc.slots := by
    show st'.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ wK_S1_rdi]; exact hv34
  have hmS : (hc.slots, 16 * t.slots.size) ∈ bF hc t g :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hmN : nblk g t ∈ bF hc t g := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hmT : tblk g t ∈ bF hc t g := List.mem_cons_self ..
  have hlive := ha.live _ hmS
  have hpre1 := gc_pre gc1 ha hr1
  have hnwN : (g 29).toNat + 32 * t.slots.size ≤ 2 ^ 64 := gc1.blk_nw hmN
  have hnwT : (g 33).toNat + 2 * t.slots.size ≤ 2 ^ 64 := gc1.blk_nw hmT
  have hNS : Apart (g 29) (32 * t.slots.size) hc.slots (16 * t.slots.size) :=
    gc1.blk_apart (r := nblk g t) (r' := (hc.slots, 16 * t.slots.size))
      (.cons _ (.cons_cons _ (.cons_cons _ .slnil)))
  have hTS : Apart (g 33) (2 * t.slots.size) hc.slots (16 * t.slots.size) :=
    gc1.blk_apart (r := tblk g t) (r' := (hc.slots, 16 * t.slots.size))
      (.cons_cons _ (.cons _ (.cons_cons _ .slnil)))
  have hneN : nblk g t ≠ (hc.slots, 16 * t.slots.size) := ne_of_apart hNS (by dsimp only; omega)
  have hneT : tblk g t ≠ (hc.slots, 16 * t.slots.size) := ne_of_apart hTS (by dsimp only; omega)
  have hIS : Apart (aOf m0) 56 hc.slots (16 * t.slots.size) := by
    unfold Apart; have := G.a_sl; omega
  refine Eventually.monoR (At2.callR hA hm hpc (hC.free S hSb σc (16 * t.slots.size))
    ⟨⟨hpre1, by rw [hrdi]; exact hlive.1, by rw [hrdi]; exact gc_free_off gc1 hr1 hmS, (by call_rule hm.df.trans r.gc.df),
        fun q _ ↦ hC.thaw _ q⟩,
      hac.stk.below hr1 (Nat.le_refl _) gc1.pre.1.1.1 gc1.pre.1.1.2.1⟩ rfl (σ := [])
    (res := []) (resM := []) (p := 5) (lim := lim0) (clim := []) (cp := [])
    (H' := HG S σ m0 hc t) (P' := PG C.rt S σ hc t m0 (hN g))
    (Rc := fun a ↦ σc.own a ∨ scratch st'.data S a ∨ InRange hc.slots (16 * t.slots.size) a ∨
      (st'.data.dmem.get? a).isNone)
    ok_wK_G fun st2 ⟨⟨σ', hfp⟩, hdf2⟩ ↦ ?_) fun _ h ↦ ⟨_, h⟩
  rw [hrdi] at hfp
  rcases hfp with ⟨⟨h0, -⟩ | ⟨-, hpost, hl⟩, hhkF⟩
  · exact absurd h0 (hpre1.2.2.1.2.2 _ hlive.1).2.2.1
  have hlv : ∀ b ∈ σc.live, b ≠ (hc.slots, 16 * t.slots.size) → b ∈ σ'.live := fun b hb hne ↦ by
    rw [hl, mem_erase_iff ha.f.2.2.1.2.1 (fun h ↦ by unfold Apart at h; dsimp only at h; omega)]
    exact ⟨hb, hne⟩
  refine ⟨gc_eff (c := kC) rfl (by decide) hB (fun b n h ↦ by cases h) gc1 ha hr1 hpost
      (fun a h ↦ ⟨h, .inl (.inr ⟨_, List.mem_cons_self .., h⟩)⟩)
      (fun a h ↦ .inl (.inr (.inr ⟨_, List.mem_cons_self .., h⟩)))
      (fun r b n hb i hi h ↦ gc_gap (c := kC) rfl hB gc1 ha (regions_lt (B := kC.toCut) hb) hb hi
        ⟨_, hmS, h⟩),
    (fun c hcp ↦ by cases hcp), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq), fun a h ↦ ?_, hdf2, ⟨σ', ?_, Frame.after_call ha.f hr1 gc1.pre.1.1.1 hpost (fun _ h ↦ h)
      fun _ h ↦ .inr (.inr (.inr ⟨_, List.mem_cons_self .., h⟩)), ?_,
      gc_no_after ha hpost fun q hq ↦ not_in_of_apart hIS G.a G.sl hq,
      gc_map_after ha hpost fun q hq ↦ not_in_of_apart hIS G.a G.sl hq, ha.hole.trans hhkF⟩,
    ?_, ?_, ?_, gc1.pre,
    gc1.grow⟩
  · rcases h with h | h
    · exact .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) cov_KG
        (by rwa [List.append_nil] at h))
    · exact .inr (.inl h)
  · -- The live blocks.
    rw [hN_blocks]
    intro b
    rw [hl, mem_erase_iff ha.f.2.2.1.2.1 (fun h ↦ by unfold Apart at h; dsimp only at h; omega),
      ha.q b]
    simp only [IndexHdr.blocks, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨h, hT⟩ | h | h, hne⟩
      · exact .inl ⟨h, fun h' ↦ h'.elim hne hT⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (⟨h, hST⟩ | h | h)
      · exact ⟨.inl ⟨h, fun h' ↦ hST (.inr h')⟩, fun h' ↦ hST (.inl h')⟩
      · exact ⟨.inr (.inl h), h ▸ hneN⟩
      · exact ⟨.inr (.inr h), h ▸ hneT⟩
  · rw [hN_blocks]
    intro b hb
    have hb' : b ∈ bF hc t g := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hmN
      · exact hmT
    suffices hne : b ≠ (hc.slots, 16 * t.slots.size) by
      have hlb : b ∈ σ'.live := hlv b (ha.live b hb').1 hne
      exact ⟨hlb, (hpost.2.2.1.2.2 b hlb).1, (ha.live b hb').2.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hneN
    · exact hneT
  · -- The growth at the `Index`.
    refine IndexAt.of_agree r.idx fun q hq ↦ ?_
    rw [(Index.WF.regrow r.gc.pre.2.2.2.1 _).2.1, hN_blocks] at hq
    have hq' : InRange (aOf m0) indexBytes q ∨ InRegions (bF hc t g) q := by
      rcases hq with hq | ⟨x, hx, hqx⟩
      · exact .inl hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .inr ⟨_, hmN, hqx⟩
        · exact .inr ⟨_, hmT, hqx⟩
    refine (gc_keep gc1 ha hr1 hpost hq' ?_).trans (walk0_keep r.gc hr0 hso hq')
    rcases hq with hq | ⟨x, hx, hqx⟩
    · exact not_in_of_apart hIS G.a G.sl hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact not_in_of_apart hNS hnwN G.sl hqx
      · exact not_in_of_apart hTS hnwT G.sl hqx
  · rw [hN_blocks]
    rintro p ⟨x, hx, hpx⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact gc1.src p ⟨_, hmN, hpx⟩
    · exact gc1.src p ⟨_, hmT, hpx⟩
  · rw [hN_blocks]
    exact disjoint_perm (.cons _ (.cons _ (.swap _ _ _)))
      (disjoint_sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
        (List.nil_sublist _))))) gc1.apart)

/-- **A leaf at the probe's start** (`115`): the table `tc` at the `Index` in the blocks `hc'`
(`Ctx`), the ghosts of the tag byte and the home slot at them. -/
theorem to_tC {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : AtI k S σ m0 old A P g st) {S' : SState}
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + tC.i))
    (hok : edgeOkF 18 σs A tC 2 S' lim = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ HI S σ m0 old g a →
      InLim (tC.envAt k (gOf σs (A.envAt k g st.data)) st'.data) tC.dirty a ∨
        HI S σ m0 old (gOf σs (A.envAt k g st.data)) a)
    {hc' : IndexHdr} {tc : Index}
    (hctx : Ctx rt S σ m0 old Q hc' tc (gOf σs (A.envAt k g st.data)) st'.data)
    (hidx : IndexAt st'.data.dmem (aOf m0) hc' tc)
    (h17 : gOf σs (A.envAt k g st.data) 17 = rspOf m0 - 80#64)
    (hrdi : gOf σs (A.envAt k g st.data) Reg64.rdi.idx = aOf m0)
    (hrsi : gOf σs (A.envAt k g st.data) Reg64.rsi.idx = (xOf m0).lane.toBitVec)
    (h23 : gOf σs (A.envAt k g st.data) 23 = hc'.tags + BitVec.ofNat 64 (hhOf tc m0))
    (h24 : gOf σs (A.envAt k g st.data) 24 = hc'.slots + BitVec.ofNat 64 (16 * hhOf tc m0)) :
    AtI k S σ m0 old tC (TF rt S σ m0 old Q hc' tc)
      (gOf σs (A.envAt k g st.data)) st' := by
  set g' := gOf σs (A.envAt k g st.data) with hg'
  have hwf := hctx.wf
  have G := geo_of hctx.apart hctx.stk
  have := G.rs; have := G.r8; have := G.a; have := G.sl; have := G.t
  obtain ⟨σc, -, -, hbl, -, -⟩ := hctx.run
  have hhn : hhOf tc m0 < tc.slots.size := home_fst_lt hwf.pow _
  have hnl : tc.slots.size ≤ 2 ^ 60 := by omega
  have h16 : 16 * hhOf tc m0 < 2 ^ 64 := by omega
  have hT : (hc'.tags + BitVec.ofNat 64 (hhOf tc m0)).toNat = hc'.tags.toNat + hhOf tc m0 :=
    toNat_off (by omega)
  have hS : (hc'.slots + BitVec.ofNat 64 (16 * hhOf tc m0)).toNat =
      hc'.slots.toNat + 16 * hhOf tc m0 := toNat_off (by omega)
  have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (by omega)
  have hregs : ∀ r b n, (tC.regions g')[r]? = some (b, n) →
      (r = 0 ∧ b.toNat = (rspOf m0).toNat - 80 ∧ n = 88) ∨ (r = 1 ∧ b.toNat = (aOf m0).toNat ∧ n = 56) ∨
      (r = 2 ∧ b = hc'.tags + BitVec.ofNat 64 (hhOf tc m0) ∧ n = 1) ∨
      (r = 3 ∧ b = hc'.slots + BitVec.ofNat 64 (16 * hhOf tc m0) ∧ n = 16) := by
    intro r b n hb
    have hb' : (tC.rs[r]?).map (fun p ↦ (g' p.1, p.2)) = some (b, n) := by
      rw [← Cut.regions_get]; exact hb
    rw [show tC.rs = [(17, 88), (Reg64.rdi.idx, 56), (23, 1), (24, 16)] from rfl] at hb'
    match r, hb' with
    | 0, hb' => simp at hb'; exact .inl ⟨rfl, by rw [← hb'.1, h17, h80], hb'.2.symm⟩
    | 1, hb' => simp at hb'; exact .inr (.inl ⟨rfl, by rw [← hb'.1, hrdi], hb'.2.symm⟩)
    | 2, hb' => simp at hb'; exact .inr (.inr (.inl ⟨rfl, by rw [← hb'.1, h23], hb'.2.symm⟩))
    | 3, hb' => simp at hb'; exact .inr (.inr (.inr ⟨rfl, by rw [← hb'.1, h24], hb'.2.symm⟩))
    | r + 4, hb' => simp at hb'
  have hmS : (hc'.slots, 16 * tc.slots.size) ∈ hc'.blocks tc.slots.size := List.mem_cons_self ..
  have hmT : (hc'.tags, tc.slots.size) ∈ hc'.blocks tc.slots.size :=
    List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hborn : ∀ q, InRegions (hc'.blocks tc.slots.size) q →
      OutI S σ m0 old q ∨ m0.dmem.get? q = none := fun q hq ↦ by
    rcases hctx.src q hq with h | h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
    · exact .inl (.inr (.inr h))
  have hfresh : Fresh2 m0 st'.data (OutI S σ m0 old) tC g' 2 := by
    intro r hr b n hb
    have hap : ∀ r2 b2 n2, r2 ≠ r → (tC.regions g')[r2]? = some (b2, n2) →
        b.toNat + n ≤ b2.toNat ∨ b2.toNat + n2 ≤ b.toNat := by
      intro r2 b2 n2 hne h2
      have := G.a_st; have := G.sl_st; have := G.t_st; have := G.a_sl; have := G.a_t
      have := G.sl_t
      rcases hregs r b n hb with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · omega
      · omega
      all_goals
        rcases hregs r2 b2 n2 h2 with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ <;> first | exact absurd rfl hne | (rw [hT] at *; rw [hS] at *; omega)
    rcases hregs r b n hb with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · omega
    · omega
    · have hin : ∀ i < 1, InRange hc'.tags tc.slots.size
          (hc'.tags + BitVec.ofNat 64 (hhOf tc m0) + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [Runtime.inRange_iff G.t, toNat_off (by rw [hT]; omega), hT]; omega
      exact ⟨fun i hi ↦ mapped_at (hbl _ hmT).2.1 (hin i hi),
        by unfold NoWrap; rw [hT]; omega, fun r2 b2 n2 hne h2 _ ↦ hap r2 b2 n2 hne h2,
        fun hnb ↦ absurd (by decide) hnb, fun _ i hi ↦ hborn _ ⟨_, hmT, hin i hi⟩⟩
    · have hin : ∀ i < 16, InRange hc'.slots (16 * tc.slots.size)
          (hc'.slots + BitVec.ofNat 64 (16 * hhOf tc m0) + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [Runtime.inRange_iff G.sl, toNat_off (by rw [hS]; omega), hS]; omega
      exact ⟨fun i hi ↦ mapped_at (hbl _ hmS).2.1 (hin i hi),
        by unfold NoWrap; rw [hS]; omega, fun r2 b2 n2 hne h2 _ ↦ hap r2 b2 n2 hne h2,
        fun hnb ↦ absurd (by decide) hnb, fun _ i hi ↦ hborn _ ⟨_, hmS, hin i hi⟩⟩
  -- The aliases at `tC`.
  have hb1' : (tC.envAt k g' st'.data).base 1 = aOf m0 := hrdi
  obtain ⟨l8', -, l32', -, -⟩ := idx_loads hb1' hidx
  have hhome' : homeS.eval (tC.envAt k g' st'.data) = BitVec.ofNat 64 (hhOf tc m0) :=
    homeS_eval hctx.n hrsi hwf.pow (by omega)
  have hsh : (Sym.bin .shl .W64 homeS (.lit 4)).eval (tC.envAt k g' st'.data) =
      BitVec.ofNat 64 (16 * hhOf tc m0) := eval_shl4 hhome' h16
  have hal : ∀ q ∈ tC.aliases, q.1.eval (tC.envAt k g' st'.data) =
      (tC.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    have hb2 : (tC.envAt k g' st'.data).base 2 = g' 23 := rfl
    have hb3 : (tC.envAt k g' st'.data).base 3 = g' 24 := rfl
    have h0 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
    intro q hq
    simp only [tC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show BinOp.apply .add .W64 ((tC.envAt k g' st'.data).load 1 32 8) (homeS.eval _) = _
      rw [l32', hhome', hb2, h23, h0, BitVec.add_zero]; simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 ((tC.envAt k g' st'.data).load 1 8 8)
        ((Sym.bin .shl .W64 homeS (.lit 4)).eval _) = _
      rw [l8', hsh, hb3, h24, h0, BitVec.add_zero]; simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 ((Sym.bin .shl .W64 homeS (.lit 4)).eval _)
        ((tC.envAt k g' st'.data).load 1 8 8) = _
      rw [l8', hsh, hb3, h24, h0, BitVec.add_zero]; simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
  exact hA.nextF (k0 := 18) (σ := σs) (p := 2) (lim := lim) (B := tC) (H' := HI S σ m0 old)
    (P' := TF rt S σ m0 old Q hc' tc) hm hpc hok hfresh hal (fun q hq ↦ by cases hq) hcov
    ⟨hctx, hidx⟩

/-- **From `112` to the probe's start** (`115`): the growth `Index.regrow t n` in the blocks `h'`. -/
theorem grow_probe_edge (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) {h' : IndexHdr} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtI k S σ m0 (hc.blocks t.slots.size) gC (PG C.rt S σ hc t m0 h') g st) :
    Eventually C.tr (fun st' ↦ ∃ g', AtI k S σ m0 (hc.blocks t.slots.size) tC
      (TF C.rt S σ m0 (hc.blocks t.slots.size)
        (LS σ (hc.blocks t.slots.size) (h'.blocks (2 * t.slots.size))) h'
        (t.regrow t.slots.size)) g' st') st := by
  obtain ⟨hdf, hrun, hidx, hsrc, hap, hpre, hg⟩ := hA.p
  have hB := base5_ghosts hA rfl rfl
  have hwf := hpre.2.2.2.1
  have hN2 := two_le_size hwf
  have G := geo_of hpre.2.2.2.2.1.2.2.1 hpre.1.1.1
  obtain ⟨hwfn, hszn, hlenn, hmemn⟩ := Index.WF.regrow hwf t.slots.size
  have htake : t.slots.toList.take t.slots.size = t.slots.toList :=
    List.take_of_length_le (by simp)
  refine At2.walkE hC.toOk hp hA (cut_in (c := gC) hC hac hpre rfl (by decide) (by decide) hB (fun b n h ↦ by cases h)) wG ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hw : writesWithin wG.S0 [] = true := by unfold writesWithin; rw [wG_S0_mem]; rfl
  have hso := hm.sameOutside_within hA.wf hw
  have hall : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q ↦ hso q (fun ⟨_, h, _⟩ ↦ by cases h)
  have hk := hm.kept_ro hA.wf
  have hidx' : IndexAt st'.data.dmem (aOf m0) h' (t.regrow t.slots.size) :=
    IndexAt.of_agree hidx fun q _ ↦ hall q
  have hrun' : RtI C.rt S σ m0 (hc.blocks t.slots.size)
      (LS σ (hc.blocks t.slots.size) (h'.blocks (2 * t.slots.size))) (h'.blocks (2 * t.slots.size))
      st'.data := by
    obtain ⟨σc, hQ, hF, hbl, hno, hma, hhk⟩ := hrun
    exact ⟨σc, hQ, Frame.step hF hk hso (fun p ⟨_, h, _⟩ ↦ by cases h)
      (fun _ _ _ _ ⟨_, h, _⟩ ↦ by cases h),
      fun b hb ↦ ⟨(hbl b hb).1, (hbl b hb).2.1.of_kept hk, (hbl b hb).2.2⟩, hno, hma.of_kept hk,
      hhk.trans (holeKept_of_match hA.wf rfl hm)⟩
  -- The ghosts the edge gives.
  set E := gC.envAt k g st.data with hE
  have hb1 : E.base 1 = aOf m0 := by rw [← hB.a]; rfl
  obtain ⟨l8, l16, l32, -, -⟩ := idx_loads hb1 hidx
  rw [hszn] at l16
  have hx : E.vars Reg64.rsi.idx = (xOf m0).lane.toBitVec := hA.fixed.regs .rsi
  have hpow : ∃ e, 0 < e ∧ 2 * t.slots.size = 2 ^ e := by
    obtain ⟨e, he, hn⟩ := hwf.pow
    exact ⟨e + 1, by omega, by rw [hn, Nat.pow_succ, Nat.mul_comm]⟩
  have hsl := G.sl
  have hhome : (homeOf (.load 1 16 8)).eval E =
      BitVec.ofNat 64 (hhOf (t.regrow t.slots.size) m0) := by
    show _ = BitVec.ofNat 64 (home (t.regrow t.slots.size).slots.size (xOf m0)).1
    rw [hszn]; exact homeOf_eval l16 hx hpow (by omega)
  have hhn : hhOf (t.regrow t.slots.size) m0 < 2 * t.slots.size := by
    show (home (t.regrow t.slots.size).slots.size (xOf m0)).1 < _
    rw [hszn]; exact home_fst_lt hpow _
  have hnwS' : h'.slots.toNat + 16 * (2 * t.slots.size) ≤ 2 ^ 64 :=
    hap.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h16 : 16 * hhOf (t.regrow t.slots.size) m0 < 2 ^ 64 := by omega
  set g' := gOf (σT (.un .trunc .W32 (.var Reg64.rdx.idx))) E with hg'
  have h21 : g' 21 = BitVec.ofNat 64 (t.regrow t.slots.size).slots.size := by
    rw [hszn]; exact l16
  have h22 : (g' 22).setWidth 32 = (reg m0 .rdx).setWidth 32 := by
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (E.vars Reg64.rdx.idx))).setWidth 32 = _
    rw [show E.vars Reg64.rdx.idx = reg m0 .rdx from hA.fixed.regs .rdx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  have h23 : g' 23 = h'.tags + BitVec.ofNat 64 (hhOf (t.regrow t.slots.size) m0) := by
    show BinOp.apply .add .W64 (E.load 1 32 8) ((homeOf (.load 1 16 8)).eval E) = _
    rw [l32, hhome]; simp only [BinOp.apply, low_W64, ext_W64]
  have h24 : g' 24 = h'.slots + BitVec.ofNat 64 (16 * hhOf (t.regrow t.slots.size) m0) := by
    show BinOp.apply .add .W64 (E.load 1 8 8)
      ((Sym.bin .shl .W64 (homeOf (.load 1 16 8)) (.lit 4)).eval E) = _
    rw [l8, eval_shl4 hhome h16]; simp only [BinOp.apply, low_W64, ext_W64]
  -- The growth: the old keys, room for the key, not holding it.
  have hlen : (t.regrow t.slots.size).len = t.len := by
    rw [hlenn, htake, ← List.countP_eq_length_filter, Array.countP_toList, hwf.len]
  have hctx : Ctx C.rt S σ m0 (hc.blocks t.slots.size)
      (LS σ (hc.blocks t.slots.size) (h'.blocks (2 * t.slots.size))) h' (t.regrow t.slots.size) g'
      st'.data := by
    refine ⟨hm.df.trans hdf, h21, h22, hwfn, ?_, hpre.1.1.1, hpre.2.2.2.2.2.1, fun j hj ↦ ?_,
      by rw [hszn]; exact hap, by rw [hszn]; exact hsrc, by rw [hszn]; exact hrun'⟩
    · rw [hszn, hlen]; have := hwf.load; omega
    · obtain ⟨hx0, hin⟩ := (hmemn _ _).mp hj
      rw [htake] at hin
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hin
      rw [Array.getElem?_toList] at hi
      exact hpre.2.2.2.2.2.2 j ⟨hx0, i, hi⟩
  exact .done _ ⟨_, to_tC hA hm hpc ok_wG_T
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) cov_GT
      (by rwa [List.append_nil] at h))) .inr)
    hctx hidx' hB.f hB.a hx h23 h24⟩

/-- **The probe's return is the contract's**, past half full: the key placed in the growth, in
its blocks `h'`, which an allocator handed out; the old blocks given back. -/
theorem post_grow (hpre : BasePre rt S σ hc t m0) (hg : t.slots.size < 2 * (t.len + 1))
    {h' : IndexHdr}
    (hsrc : ∀ p, InRegions (h'.blocks (2 * t.slots.size)) p →
      σ.own p ∨ Unm m0 p ∨ InRegions (hc.blocks t.slots.size) p)
    (hap : Disjoint (stackRegion m0 (S + insertFrame) :: (aOf m0, indexBytes) ::
      h'.blocks (2 * t.slots.size)))
    {st : MachineState}
    (h : DoneI rt S σ m0 (hc.blocks t.slots.size)
      (LS σ (hc.blocks t.slots.size) (h'.blocks (2 * t.slots.size))) h' (t.regrow t.slots.size)
      st) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ InsertPost rt S σ hc t m0 st.data := by
  obtain ⟨hpc, hsp, hsv, hdf, hidx, σc, hQ, hF, hbl, hno, -, hhk⟩ := h
  have hszn := (Index.WF.regrow hpre.2.2.2.1 t.slots.size).2.1
  rw [hszn] at hbl
  have hsz' : (t.insert (xOf m0) (kOf m0)).slots.size = 2 * t.slots.size := by
    rw [Index.insert_of_grow hg, place_size, hszn]
  obtain ⟨hnw, hpw⟩ := hap
  refine ⟨hpc, hsp, hdf, σc, h', post_rel hsv hF, hno, ?_, ?_, .inl hg,
    ⟨.inr ?_, hhk⟩⟩
  · show IndexAt _ _ _ (t.insert (xOf m0) (kOf m0))
    rw [Index.insert_of_grow hg]; exact hidx
  · show LiveSwap σ σc (hc.blocks t.slots.size) (h'.blocks (t.insert (xOf m0) (kOf m0)).slots.size)
    rw [hsz']; exact hQ
  · show ∀ b ∈ h'.blocks (t.insert (xOf m0) (kOf m0)).slots.size, _
    rw [hsz']
    intro b hb
    have hst := hnw _ (List.mem_cons_self ..)
    have hbw := hnw b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
    have hsb := (List.pairwise_cons.mp hpw).1 b (List.mem_cons_of_mem _ hb)
    refine ⟨(hbl b hb).2.1, (hbl b hb).2.2, fun i hi ↦ ⟨?_, not_own_of_live hF.2.2.1 (hbl b hb).1
      (inRange_off0 hi), fun hs ↦ not_in_of_apart hsb hst hbw hs (inRange_off0 hi)⟩⟩
    rcases hsrc _ ⟨b, hb, inRange_off0 hi⟩ with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- **`Index::insert` from its entry**, using `malloc`'s, `calloc`'s and `free`'s contracts: with room
for the key, the key placed in the table's blocks; past half full, the table regrown in two new blocks
(re-inserting each key by `Index::insert` itself, which then has room), the old blocks given back, and
the key placed. A run that does not return is at an allocation failure, or at `capacity_overflow` from
`2 ^ 58` slots on. -/
theorem insert_grow (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) (hSb : C.rt.budget ≤ S)
    (hpre : InsertPre C.rt S σ hc t m0) {Stp : MachineState → Prop} (hal : ∀ st, AllocAbort st → Stp st)
    (hstop : 2 ^ 58 ≤ t.slots.size → ∀ st, AtStop st → Stp st) :
    Eventually C.tr (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      InsertPost C.rt S σ hc t m0 st.data) ∨ Stp st) ⟨m0, Host.addrOf k⟩ := by
  have hS : insertFrame ≤ S := hpre.2.2.1
  have hb := basePre_of hpre
  refine insert_run hC hac hp hb (fun _ h ↦ hstop h) fun hg h58 st1 hm hpc ↦ ?_
  refine Eventually.bindR (mal_edge hC hac hSb hb hg h58 hm hpc) fun _ ⟨_, hA2⟩ ↦ ?_
  refine zero_run hC hac hp (fun _ h ↦ .inr (hal _ h)) (fun g st0 hA hg1 st' hm' hpc' ↦ ?_) hA2
  refine Eventually.bindR (cal_edge hC hac hSb hA hg1 hm' hpc') fun _ ⟨_, hA3⟩ ↦ ?_
  refine Eventually.bindR (tags_edge hC hac hp hSb hA3) fun _ h ↦ h.elim (fun h ↦ .done _ (.inr (hal _ h)))
    fun ⟨_, hA4⟩ ↦ ?_
  refine Eventually.bindR (empty_edge hC hac hp hA4) fun _ ⟨g5, hA5⟩ ↦ ?_
  refine loop_run hC hac hp hS (fun _ h ↦ .inr (hal _ h)) (fun g6 st6 hA6 ↦ ?_) g5 _ hA5
  refine Eventually.bindR (kfree_edge hC hac hp hSb hA6) fun _ ⟨_, hA7⟩ ↦ ?_
  obtain ⟨-, -, -, hsrc, hap, -, -⟩ := hA7.p
  refine Eventually.bindR (grow_probe_edge hC hac hp hA7) fun _ ⟨_, hA8⟩ ↦ ?_
  exact (probe_spec hC hac hp hb.2.2.2.2.1.2.2.2.2 hA8).monoR fun _ h ↦
    .inl (post_grow hb hg hsrc hap h)

/-- **`Index::insert` under the run `C`**, the `Index` among the run's bytes; it stops at a stop entry. -/
theorem insert_run_spec (hC : C.OkW) (hp : Placed code k) (hSb : C.rt.budget ≤ S) (σ : RtState) (hc : IndexHdr) (t : Index) :
    C.FnS AtStop (S + insertFrame) (Kraken.label! indexInsertLabel)
      (fun m ↦ InsertPre C.rt S σ hc t m ∧ ∀ q, InRange (reg m .rdi) indexBytes q → C.Mine q) (InsertPost C.rt S σ hc t) := by
  intro m0 ⟨hpre, hix⟩ hstk
  rw [entry_addr hp]
  exact insert_grow hC ⟨hstk, hix⟩ hp hSb hpre (fun _ h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1) fun _ _ h ↦ h

/-- **`Index::insert` below `2 ^ 58` slots, under the run `C`**: it stops only on an allocation failure. -/
theorem insert_alloc_run_spec (hC : C.OkW) (hp : Placed code k) (hSb : C.rt.budget ≤ S) (σ : RtState) (hc : IndexHdr) (t : Index)
    (h58 : t.slots.size < 2 ^ 58) :
    C.FnS AllocAbort (S + insertFrame) (Kraken.label! indexInsertLabel)
      (fun m ↦ InsertPre C.rt S σ hc t m ∧ ∀ q, InRange (reg m .rdi) indexBytes q → C.Mine q) (InsertPost C.rt S σ hc t) := by
  intro m0 ⟨hpre, hix⟩ hstk
  rw [entry_addr hp]
  exact insert_grow hC ⟨hstk, hix⟩ hp hSb hpre (fun _ h ↦ h) fun h ↦ absurd h58 (Nat.not_lt.mpr h)

/-- **`Index::insert` meets its contract** (`InsertSpec`) in the program's own run. -/
theorem insert_spec {rt : Runtime} (hC : (seqCfg rt).OkW) (hp : Placed code k) (hSb : rt.budget ≤ S) : InsertSpec rt S :=
  fun σ hc t m0 hpre ↦ insert_run_spec hC hp hSb σ hc t m0 ⟨hpre, fun _ _ _ ↦ ⟨trivial, trivial⟩⟩ fun _ _ ↦ trivial

/-- **`InsertAllocSpec`** in the program's own run. -/
theorem insert_alloc_spec {rt : Runtime} (hC : (seqCfg rt).OkW) (hp : Placed code k) (hSb : rt.budget ≤ S) : InsertAllocSpec rt S :=
  fun σ hc t h58 m0 hpre ↦
    insert_alloc_run_spec hC hp hSb σ hc t h58 m0 ⟨hpre, fun _ _ _ ↦ ⟨trivial, trivial⟩⟩ fun _ _ ↦ trivial

end

#guard_axioms insert_run_spec
#guard_axioms insert_alloc_run_spec
#guard_axioms insert_spec
#guard_axioms insert_alloc_spec

end ProverX64V3Clmul.Hints.Insert
