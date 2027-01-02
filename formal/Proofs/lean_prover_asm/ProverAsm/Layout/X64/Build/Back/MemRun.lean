module

public import ProverAsm.Layout.X64.Build.Fences
public import ProverAsm.Layout.X64.Build.Back.MemFacts
public import ProverAsm.Layout.X64.Build.Back.MemWalks
public import ProverAsm.Layout.X64.Build.Back.FreshExt
public import ProverAsm.Layout.X64.Build.Back.BcInline
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Cells

/-!
# The memory's columns (D4) (x86-64): the small memory's loop

- `open4`: an edge to a cell: the cell, its count's power and its four slots become regions.
- `cell_step`, `cell_write`, `cell_next`, `cells_run`: the loop over the cells of a small memory.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Disp
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The windows' addresses. -/
def G4 (wins : Array Win) (ba : BufAddrs) (g : Nat → BitVec 64) : Prop := ∀ c < 4, g (268 + c) = colOf ba wins c

/-- The first page's address, 0 with no page. -/
def page0 (a : BuildArgs) : BitVec 64 := if a.mem.pages.size = 0 then 0 else a.pages 0

/-- **The job's environment**, in the frame at `F`: the execution at `ex`, `g_powers`' buffer at `gb`. -/
def env4 (a : BuildArgs) (ba : BufAddrs) (wins : Array Win) (F ex gb : BitVec 64) : MemoryImageEnv where
  data := F + BitVec.ofNat 64 1344
  x := ex
  pl := F + BitVec.ofNat 64 2168
  q := F + BitVec.ofNat 64 928
  cp := F + BitVec.ofNat 64 960
  gp := F + BitVec.ofNat 64 1264
  gb := gb
  pages := a.pages
  pb := a.pagesBuf
  cols := (List.range 4).map (colOf ba wins)

/-- The memory as a claim of the closure sees it. -/
def ctx4 (a : BuildArgs) (ba : BufAddrs) (wins : Array Win) (m0 : MachineData) (gb : BitVec 64) : MemoryImage.Ctx :=
  ⟨m0, 0, 0, env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) gb, a.mem, gPowers a.run.span, a.mem.len, ⟨0, 0, 0⟩⟩

section
variable [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64)
  (m0 : MachineData) (g0 : Nat → BitVec 64) (dS : MachineData) (wins : Array Win) (b : Bufs) (l : Nat → BitVec 64 × Nat)
      (σ : RtState) (ba : BufAddrs)

/-- **The loop's head** at cell `i` (2348). -/
def Head4 (i : Nat) (st : MachineState) : Prop :=
  ∃ g, AtT cd m0 c2348 (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba i) g st ∧ G4 wins ba g ∧
      g 264 = page0 a ∧
    g 265 = BitVec.ofNat 64 i ∧
    i < a.mem.len

/-- **At cell `i`** (2361). -/
def Cell4 (i : Nat) (st : MachineState) : Prop :=
  ∃ g, AtT cd m0 c2361 (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba i) g st ∧ G4 wins ba g ∧
      g 264 = page0 a ∧
    g 265 = BitVec.ofNat 64 i ∧
    i < a.mem.len ∧ g 266 = (ctx4 a ba wins m0 (g0 22)).cellAddr i ∧
    g 267 = g0 22 + BitVec.ofNat 64 (8 * ((ctx4 a ba wins m0 (g0 22)).cellOf i).count) ∧ ∀ c < 4, g (272 + c) = slotM ba
        wins c i

/-- **Cell `i` is written** (2379). -/
def Wrote4 (i : Nat) (st : MachineState) : Prop :=
  ∃ g, AtT cd m0 c2379 (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba (i + 1)) g st ∧ G4 wins ba g ∧
      g 264 = page0 a ∧
    g 265 = BitVec.ofNat 64 i ∧ i < a.mem.len

/-- **All cells are written** (2382). -/
def End4 (st : MachineState) : Prop := ∃ g, AtT cd m0 c2382 (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba
    a.mem.len) g st

end

end

public section

/-! ## Ghosts and values -/

section
variable [Host] {cd : Nat} {m0 : MachineData} {A : Cut2} {st : MachineState}

/-- **New ghosts** `f` at `ks`, for facts that read the ghosts below `264` only. -/
theorem sets {I : (Nat → BitVec 64) → MachineData → Prop} (hI : ∀ g g' d, (∀ j < 264, g' j = g j) → I g d → I g' d)
    (f : Nat → BitVec 64) :
    ∀ (ks : List Nat) {g : Nat → BitVec 64}, AtT cd m0 A I g st → (∀ n ∈ ks, 264 ≤ n ∧ (∀ p ∈ A.rs, p.1 ≠ n) ∧
        stFree (some n) A.S = true) →
      ∃ g1, AtT cd m0 A I g1 st ∧ (∀ j ∈ ks, g1 j = f j) ∧ ∀ j, j ∉ ks → g1 j = g j
  | [], g, hA, _ => ⟨g, hA, fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl⟩
  | n :: ks, g, hA, hk => by
    obtain ⟨g1, hA1, h1, h2⟩ := sets hI f ks hA fun n hn ↦ hk n (List.mem_cons_of_mem _ hn)
    obtain ⟨k1, k2, k3⟩ := hk n List.mem_cons_self
    refine ⟨setG g1 n (f n), At2.update hA1 (by omega) k2 k3 (fun _ ↦ Iff.rfl) (hI _ _ _ (fun j hj ↦ setG_ne (by omega))
        hA1.p), fun j hj ↦ ?_,
      fun j hj ↦ ?_⟩
    · by_cases he : j = n
      · rw [he, setG_eq]
      · rw [setG_ne he]
        exact h1 j ((List.mem_cons.1 hj).resolve_left he)
    · rw [setG_ne fun he : j = n ↦ hj (by rw [he]; exact List.mem_cons_self)]
      exact h2 j fun hx ↦ hj (List.mem_cons_of_mem _ hx)

end

theorem shr10 {n : Nat} (h : n < 2 ^ 64) : BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 10) =
    BitVec.ofNat 64 (n / 1024) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 10) = 10 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
      Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb
    : BitVec
    64} {sc : Scratches}
    {a : BuildArgs} {cd κ : Nat}
  {m0 dS d : MachineData} {g0 g g' : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat}
      {σ : RtState} {ba : BufAddrs}
    {i m : Nat}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {st st' : MachineState} {lf : Leaf}
      {lim : List (Nat × Nat × Nat)} {R : MachineState → Prop}
    {stp : Bool}

/-- The memory's length, the ghost 24. -/
theorem len_ghost (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hB : BaseK T cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d) :
    g 24 = BitVec.ofNat 64 a.mem.len ∧ a.mem.len < 2 ^ 64 := by
  rw [hB.base.2.2.2.2.1 24 (by decide) (by decide)]
  exact ⟨ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.wordAt_of_usizeAt h.args.1.1.2.1),
      h.args.1.1.2.1.1⟩

omit [Host] in
theorem tgt4_plain {i : Nat} {t : Tgt} (h : tgt4 i = some t) : stopSites.contains i = false := by
  unfold tgt4 at h
  split at h <;> cases h <;> decide

/-- **The edge of a leaf of a walk of D4**, to any target there. -/
theorem leaf4 (hlf : LeafIs A lim stp tgt4 lf) :
    ∀ t : Tgt, tgt4 t.e.B.i = some t → lf.stop = .at t.e.B.i → edgeT A lim t lf.S = true :=
  fun _ ht hs ↦ hlf.toEdge hs (tgt4_plain ht) ht

/-- The build's own writes of a walk within the frame and `IN_TASK`. -/
theorem walk4 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp
    cell sc a cd tb m0 κ g0 dS wins b
    l σ ba)
    (hA : AtT cd m0 A (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g st)
    (h0 : A.rs[0]? = some (17, 2888 + 8))
      (h4 : A.rs[4]? = some (56, 1))
    (hm : m ≤ a.mem.len) (hw : writesWithin lf.S limF = true) (hl : lf.Holds (A.envAt cd g st.data) cd st')
    (he : ∀ j < 264, g' j = g j) :
    I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m g' st'.data := by
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := (hA.p.base C).base.2.2.2.1
  exact hA.p.move h hS8 C hm he hl.1.df (hl.1.kept_ro hA.wf) (hl.1.sameOutside_within hA.wf hw) fun q hq ↦
      (inLimF h hA h0 h4 h56 hq).imp_right .inl

/-- **An edge of D4** with no new region. -/
theorem edge4 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp
    cell sc a cd tb m0 κ g0 dS wins b
    l σ ba)
    (hA : AtT cd m0 A (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g st)
    (h0 : A.rs[0]? = some (17, 2888 + 8))
      (h4 : A.rs[4]? = some (56, 1))
    (hm : m ≤ a.mem.len) {t : Tgt} (hna : t.na = []) (hnb : t.nb = []) (hs : lf.stop = .at t.e.B.i)
    (hok : edgeT A limF t lf.S = true)
    (hw : writesWithin lf.S limF = true)
    (hrs : t.e.B.rs.length ≤ pB (σB t.e lf.S) [] A t.e.B) (ho : ∀ q ∈ σB t.e lf.S, 264 ≤ q.1)
    (hl : lf.Holds (A.envAt cd g st.data) cd st') :
    AtT cd m0 t.e.B (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m)
        (gOf (σB t.e lf.S) (A.envAt cd g st.data)) st' := by
  have I' := walk4 h hS8 C hA h0 h4 hm hw hl (g' := gOf (σB t.e lf.S) (A.envAt cd g st.data)) fun j hj ↦ gOf_low ho _ hj
  obtain ⟨hmt, -, hpc⟩ := hl
  rw [hs] at hpc
  exact hA.edge hmt hpc hok (fresh2_none hrs) (fun _ hq ↦ absurd (hna ▸ hq) List.not_mem_nil) (fun _ hq ↦
      absurd (hnb ▸ hq) List.not_mem_nil) fun _ _
    _ ↦ I'

omit [Host] in
/-- The writes of a leaf with an edge. -/
theorem edge_writes {t : Tgt} (hok : edgeT A lim t lf.S = true) : writesWithin lf.S lim = true := by
  simp only [edgeT, Bool.and_eq_true, Bool.or_eq_true] at hok
  have h2 : edgeOk2 (σB t.e lf.S) A t.e.B (pB (σB t.e lf.S) [] A t.e.B) lf.S lim = true :=
      hok.1.elim edgeOk2_of_edgeOkF id
  simp only [edgeOk2, Bool.and_eq_true] at h2
  exact h2.1.1.2

/-- The frame's region at a cut. -/
theorem frag17 (hA : AtT cd m0 A P g st) (h0 : A.rs[0]? = some (17, 2888 + 8)) (he : g' 17 = g 17) :
    g' 17 = Fragment.fragBase m0 := by
  have := Fragment.region0 hA h0 st.data
  change (A.regions g)[0]? = _ at this
  rw [Cut.regions_get, h0] at this
  exact he.trans (congrArg Prod.fst (Option.some.inj this))

/-! ## A cell -/

/-- A cell's count is below the span. -/
theorem count_lt (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hi : i < a.mem.len) :
    ((ctx4 a ba wins m0 (g0 22)).cellOf i).count < a.run.span := h.counts i hi

/-- **The cell and its count's power are regions**, with the cell's slots. -/
theorem open4 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp
    cell sc a cd tb m0 κ g0 dS wins b
    l σ ba)
    (hA : AtT cd m0 A (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba i) g st) (hAr : A.rs = rsE)
    (hAl : A.labels = labs1)
    (hi : i < a.mem.len) (he : ∀ j < 264, g' j = g j) {d' : MachineData} (I' : I4 rt S σ0 T pool wp cell sc a tb m0 g0
    dS wins b l σ ba i g' d')
    (h66 : g' 266 = (ctx4 a ba wins m0 (g0 22)).cellAddr i)
    (h67 : g' 267 = g0 22 + BitVec.ofNat 64 (8 * ((ctx4 a ba wins m0 (g0 22)).cellOf i).count))
    (h72 : ∀ c < 4, g' (272 + c) = slotM ba wins c i) :
    Fresh2 m0 d' (fun _ ↦ True) c2361 g' 24 := by
  have hB := I'.base C
  have hla := I'.past.rt.1.2.1
  have hgbE : gbOf g0 ∈ blocksE g0 ba b := List.mem_cons_self
  have hct := count_lt (g0 := g0) (ba := ba) (wins := wins) h hi
  have hspn := span_eq h hB.base
  rw [I'.old 26 (by decide)] at hspn
  -- the cell's bytes
  have b24 : ∀ k < 32, InRegions (cellReads a m0) (g' 266 + BitVec.ofNat 64 k) := fun k hk ↦ by
    rw [h66]
    unfold MemoryImage.Ctx.cellAddr
    split
    · rename_i hpg
      rw [add_ofNat_add]
      exact ⟨(a.pages (i / 2 ^ 16), 32 * 2 ^ 16), List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 hpg,
          rfl⟩), inR _ (by
        have := Nat.mod_lt i (show 0 < 2 ^ 16 by decide); omega)⟩
    · exact ⟨(addrOf unwrittenCellLabel, 32), by simp [cellReads], inR _ hk⟩
  have n24 : NoWrap (g' 266) 32 := by
    rw [h66]
    unfold MemoryImage.Ctx.cellAddr
    split
    · rename_i hpg
      obtain ⟨-, -, -, hn, -⟩ := h.args.1.1.2.2.2.2 _ hpg
      have := Nat.mod_lt i (show 0 < 2 ^ 16 by decide)
      unfold NoWrap at hn ⊢
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by show (a.pages _).toNat + _ < _; omega)]
      show (a.pages _).toNat + _ + _ ≤ _
      omega
    · exact (h.regions.2.1 (addrOf unwrittenCellLabel, 32) (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.2 ⟨(unwrittenCellLabel, List.replicate 32 0),
        by simp [buildTables, unwrittenCellTables], rfl⟩)))).1.1
  have b25 : ∀ k < 8, InRange (gbOf g0).1 (gbOf g0).2 (g' 267 + BitVec.ofNat 64 k) := fun k hk ↦ by
    rw [h67, add_ofNat_add]
    exact inR _ (by show _ < 8 * (g0 26).toNat; omega)
  have hgm := hla.2.2 _ (C.bufs.byte hgbE (b25 0 (by decide))).1
  have n25 : NoWrap (g' 267) 8 := noWrap_in hgm.2.1 (Nat.le_of_lt (Nat.lt_trans hgm.2.2.2.1 (by decide))) (by decide) (by decide) b25
  have r24 : (c2361.regions g')[24]? = some (g' 266, 32) := rfl
  have r25 : (c2361.regions g')[25]? = some (g' 267, 8) := rfl
  have r26 : ∀ c < 4, (c2361.regions g')[26 + c]? = some (g' (272 + c), 8) := by
    intro c hc
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hlen : c2361.rs.length = 30 := by decide +kernel
  have hro : 24 ∈ c2361.ro ∧ 25 ∈ c2361.ro ∧ ∀ c < 4, 26 + c ∉ c2361.ro := by decide +kernel
  have hr3 : ∀ {r c n}, 24 ≤ r → (c2361.regions g')[r]? = some (c, n) → r = 24 ∨ r = 25 ∨ ∃ c < 4, r = 26 + c :=
      fun {r c n} hr hrb ↦ by
    rw [Cut.regions_get] at hrb
    rcases Nat.lt_or_ge r 30 with h | h
    · rcases (show r = 24 ∨ r = 25 ∨ r - 26 < 4 ∧ 26 ≤ r by omega) with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨r - 26, h.1, by omega⟩)
    · rw [List.getElem?_eq_none (show c2361.rs.length ≤ r by rw [hlen]; exact h)] at hrb
      cases hrb
  refine fresh_ext h hS8 C.bufs hla (frag17 hA (by rw [hAr]; rfl) (he 17 (by decide))) hB.base.2.2.2.1 I'.old (Wn :=
      WinB ba wins (· < 4))
    (fun hq ↦ let ⟨x, hx, _, _, hin, _⟩ := C.byte hq; ⟨x, hx, hin⟩) (by decide +kernel)
    (fun hr hlt k hk ↦ ext_cls hA (hA.p.base C) hAr hAl (by decide +kernel) hA.p.old he hr hlt hk) (fun r c n hr hrb ↦
    ?_)
    fun r r2 c n c2 n2 h1 h2 hne ha hb hr hr2 ↦ ?_
  · rcases hr3 hr hrb with rfl | rfl | ⟨c', hc', rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r24.symm.trans hrb))
      refine ⟨n24, .inl ⟨hro.1, .inl fun k hk ↦ ?_⟩⟩
      have K := (cell_src h hS8 I'.past (b24 k hk)).1
      exact ⟨K.job.mapped, K.own, K.frame, K.stack, K.task⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r25.symm.trans hrb))
      exact ⟨n25, .inl ⟨hro.2.1, .inr b25⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((r26 c' hc').symm.trans hrb))
      rw [h72 c' hc']
      exact ⟨(C.slot hc' hi).2, .inr ⟨hro.2.2 c' hc', fun k hk ↦ C.win_iff.2 ⟨c', hc', i, hi, inR _ hk⟩⟩⟩
  · rcases hr3 h1 hr with rfl | rfl | ⟨c1, hc1, rfl⟩
    · exact absurd hro.1 ha
    · exact absurd hro.2.1 ha
    · rcases hr3 h2 hr2 with rfl | rfl | ⟨c3, hc3, rfl⟩
      · exact absurd hro.1 hb
      · exact absurd hro.2.1 hb
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((r26 c1 hc1).symm.trans hr))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((r26 c3 hc3).symm.trans hr2))
        refine @ProverX64V3Clmul.Trace.apart_of_not_inRange _ _ _ _ (by decide) (by decide) fun k hk hin ↦ ?_
        rw [h72 c1 hc1] at hin
        rw [h72 c3 hc3] at hin
        exact C.slot_ne hc3 hc1 hi hi (.inl fun e ↦ hne (by rw [e])) (inR _ hk) hin

/-- **To cell `i`** (2348 to 2361). -/
theorem cell_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (hsm : a.mem.len < 1024)
    (H : Head4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Cell4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba i
        st') st := by
  obtain ⟨g, hA, G, h64, h65, hi⟩ := H
  obtain ⟨g1, hA1, f1, f2⟩ := sets (A := c2348) (I := I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba i)
      (fun _ _ _ he hI ↦ I4.ghost hI he)
    (fun j ↦ if j = 267 then g0 22 + BitVec.ofNat 64 (8 * ((ctx4 a ba wins m0 (g0 22)).cellOf i).count) else slotM ba
    wins (j - 272) i)
    [267, 272, 273, 274, 275] hA (by decide +kernel)
  have G1 : G4 wins ba g1 := fun c hc ↦ (f2 _ (by simp; omega)).trans (G c hc)
  have k64 := (f2 264 (by decide)).trans h64
  have k65 := (f2 265 (by decide)).trans h65
  refine AtT.walkB hp hA1 m3_ok hA1.pc hA1.m fun lf hc hlf st' hl ↦ ?_
  have co := fun {c : SBool} {v : Bool} (hq : lf.conds.contains (c, v) = true) ↦
      mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hq)
  rw [chkM3, Bool.or_eq_true] at hc
  rcases hc with hc | hx
  · have hof : offP.eval (c2348.envAt cd g1 st.data) = BitVec.ofNat 64 (i % 65536) := by
      show BinOp.apply .bzhi .W64 (g1 265) (BitVec.ofNat 64 16) = _
      rw [k65, MemoryImage.bzhi16]
    have h1 := co hc
    rw [show pastP.eval (c2348.envAt cd g1 st.data) = _ from congrArg₂ (fun x y ↦ !x && !y)
      (ult_eval (y := .lit 65535) hof (n := 65535) rfl (by omega) (by decide))
      (eq_eval (y := .lit 65535) hof (n := 65535) rfl (by omega) (by decide))] at h1
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    omega
  have hed := leaf4 hlf
  simp only [Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨hs, hw⟩, hpB⟩, ho⟩, c1⟩, c2⟩ := hx
  have hs := beq_iff_eq.1 hs
  have ho : ∀ q ∈ σB { B := c2361 } lf.S, 264 ≤ q.1 := fun q hq ↦ of_decide_eq_true (List.all_eq_true.1 ho q hq)
  have k : ∀ j < 264, gOf (σB { B := c2361 } lf.S) (c2348.envAt cd g1 st.data) j = g1 j := fun j hj ↦ gOf_low ho _ hj
  have ks : ∀ j ∈ [264, 265, 267, 268, 269, 270, 271, 272, 273, 274, 275], gOf (σB { B := c2361 } lf.S)
      (c2348.envAt cd g1 st.data) j = g1 j :=
    fun j hj ↦ gOf_same (List.all_eq_true.1 c1 j hj)
  have I' := walk4 h hS8 C hA1 rfl rfl (Nat.le_of_lt hi) hw hl k
  obtain ⟨hcs, hun⟩ := cells_at h hS8 I'.past
  have hzp : zPage.eval (c2348.envAt cd g1 st.data) = decide (a.mem.pages.size = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g1 264) (g1 264)) (BitVec.ofNat 64 0) = _
    rw [show ∀ x : BitVec 64, BinOp.apply .and .W64 x x = x from fun x ↦ by
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self], k64]
    unfold page0
    split
    · rename_i h0
      rw [decide_eq_true h0]
      decide
    · rename_i h0
      rw [decide_eq_false h0]
      obtain ⟨-, -, -, -, h5⟩ := hcs
      have hn := (h5 0 (Nat.pos_of_ne_zero h0)).2.2.1
      simp only [CmpOp.apply, low_W64]
      exact beq_false_of_ne fun e ↦ hn (by rw [e]; rfl)
  have v66 : gOf (σB { B := c2361 } lf.S) (c2348.envAt cd g1 st.data) 266 = (ctx4 a ba wins m0 (g0 22)).cellAddr i := by
    have e0 : i / 2 ^ 16 = 0 := Nat.div_eq_of_lt (by omega)
    have e1 : i % 2 ^ 16 = i := Nat.mod_eq_of_lt (by omega)
    unfold MemoryImage.Ctx.cellAddr
    rw [e0, e1]
    rcases (Bool.or_eq_true_iff.1 c2) with c2 | c2 <;> (rw [Bool.and_eq_true] at c2; have h1 := co c2.1; rw [hzp] at h1)
    · rw [ite_eq_right (show ¬ 0 < (ctx4 a ba wins m0 (g0 22)).mem.pages.size by
        show ¬ 0 < a.mem.pages.size; have := of_decide_eq_true h1; omega)]
      exact gOf_some c2.2
    · have h0 := of_decide_eq_false h1
      rw [ite_eq_left (show 0 < (ctx4 a ba wins m0 (g0 22)).mem.pages.size from Nat.pos_of_ne_zero h0)]
      refine (gOf_some c2.2).trans ?_
      show BinOp.apply .add .W64 (g1 264) (BinOp.apply .shl .W64 (BinOp.apply .bzhi .W64 (g1 265) (BitVec.ofNat 64 16))
          (BitVec.ofNat 64 5)) = _
      rw [k65, MemoryImage.bzhi16, Nat.mod_eq_of_lt (show i < 65536 by omega), MemoryImage.shl_ofNat (by omega) (by
          decide), k64]
      unfold page0
      rw [ite_eq_right h0]
      show a.pages 0 + BitVec.ofNat 64 (i * 32) = a.pages 0 + _
      rw [Nat.mul_comm]
  have v67 := (ks 267 (by decide)).trans (f1 267 (by decide))
  have v72 : ∀ c < 4, gOf (σB { B := c2361 } lf.S) (c2348.envAt cd g1 st.data) (272 + c) = slotM ba wins c i :=
      fun c hc ↦ by
    have hm : 272 + c ∈ [272, 273, 274, 275] := by simp; omega
    refine (ks _ (by simp at hm ⊢; omega)).trans ((f1 _ (List.mem_cons_of_mem _ hm)).trans ?_)
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have G' : G4 wins ba (gOf (σB { B := c2361 } lf.S) (c2348.envAt cd g1 st.data)) := fun c hc ↦
      (ks _ (by simp; omega)).trans (G1 c hc)
  have v65 := (ks 265 (by decide)).trans k65
  have hfr := open4 h hS8 C hA1 rfl rfl hi k I' v66 v67 v72
  have hcb := (MemoryImage.cell_bytes (x := ctx4 a ba wins m0 (g0 22)) hcs hun i).2.2
  obtain ⟨hmt, -, hpc⟩ := hl
  rw [hs] at hpc
  refine .done _ ⟨_, ?_, G', (ks 264 (by decide)).trans k64, v65, hi, v66, v67, v72⟩
  generalize hg' : gOf (σB { B := c2361 } lf.S) (c2348.envAt cd g1 st.data) = g' at *
  subst hg'
  refine hA1.edge (t := { e := { B := c2361 }, na := al4 }) hmt hpc (hed { e := { B := c2361 }, na := al4 } rfl hs)
    (by rw [beq_iff_eq.1 hpB]; exact hfr) (fun q hq ↦ ?_)
    (fun _ hq ↦ absurd hq List.not_mem_nil) fun _ _ _ ↦ I'
  have z0 : ∀ y : BitVec 64, y + BitVec.ofInt 64 0 = y := fun y ↦ BitVec.add_zero y
  have sl : ∀ c < 4, gOf (σB { B := c2361 } lf.S) (c2348.envAt cd g1 st.data) (268 + c) + gOf (σB { B := c2361 } lf.S)
    (c2348.envAt cd g1 st.data) 265 * BitVec.ofNat 64 8 =
      gOf (σB { B := c2361 } lf.S) (c2348.envAt cd g1 st.data) (272 + c) + BitVec.ofInt 64 0 := fun c hc ↦ by
    rw [z0, v72 c hc, G' c hc, v65, ← BitVec.ofNat_mul, Nat.mul_comm]
    rfl
  simp only [al4, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (z0 _).symm
  · refine Eq.trans ?_ (z0 _).symm
    refine Eq.trans ?_ v67.symm
    have hld : (Sym.load 24 24 4).eval (c2361.envAt cd (gOf (σB { B := c2361 } lf.S) (c2348.envAt cd g1 st.data))
        st'.data) =
        BitVec.ofNat 64 ((ctx4 a ba wins m0 (g0 22)).cellOf i).count := by
      refine ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' ?_
      show WordAt st'.data.dmem (gOf (σB { B := c2361 } lf.S) (c2348.envAt cd g1 st.data) 266 + BitVec.ofNat 64 24) 4 _
      rw [v66]
      exact hcb
    show gOf (σB { B := c2361 } lf.S) (c2348.envAt cd g1 st.data) 22 + (Sym.load 24 24 4).eval _ * BitVec.ofNat 64 8 = _
    rw [hld, I'.old 22 (by decide), ← BitVec.ofNat_mul, Nat.mul_comm]
    rfl
  · exact sl 0 (by decide)
  · exact sl 1 (by decide)
  · exact sl 2 (by decide)
  · exact sl 3 (by decide)

/-- **Cell `i` is written** (2361 to 2379). -/
theorem cell_write (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (H : Cell4 rt S σ0 T pool wp cell sc a cd tb
    m0
    g0 dS wins b l σ ba i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Wrote4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba
        i st') st := by
  obtain ⟨g, hA, G, h64, h65, hi, h66, h67, h72⟩ := H
  refine AtT.walkB hp hA m4_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  obtain ⟨hcs, hun⟩ := cells_at h hS8 hA.p.past
  rw [chkM4, Bool.or_eq_true] at hc
  rcases hc with hc | hx
  · have hct := count_lt (g0 := g0) (ba := ba) (wins := wins) h hi
    have h26 := span_eq h (hA.p.base C).base
    have hlt : a.run.span < 2 ^ 64 := h26 ▸ (g 26).isLt
    have e26 : (Sym.var 26).eval (c2361.envAt cd g st.data) = BitVec.ofNat 64 a.run.span :=
      (self64 (g 26)).trans (by rw [h26])
    have hc4 : (Sym.load 24 24 4).eval (c2361.envAt cd g st.data) =
        BitVec.ofNat 64 ((ctx4 a ba wins m0 (g0 22)).cellOf i).count :=
      ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by
        show WordAt st.data.dmem (g 266 + BitVec.ofNat 64 24) 4 _
        rw [h66]
        exact (MemoryImage.cell_bytes (x := ctx4 a ba wins m0 (g0 22)) hcs hun i).2.2)
    have h1 := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hc)
    rw [show overP.eval (c2361.envAt cd g st.data) = _ from congrArg₂ (· || ·) (ult_eval e26 hc4 hlt (by omega))
      (eq_eval e26 hc4 hlt (by omega))] at h1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    omega
  have hed := leaf4 hlf
  simp only [Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨ho, hs⟩, hw⟩, c1⟩, c2⟩ := hx
  have hs := beq_iff_eq.1 hs
  obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2379 } }) ho (.inl hs) rfl
  have k : ∀ j < 264, gOf (σB { B := c2379 } lf.S) (c2361.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low o2 _ hj
  have ks : ∀ j ∈ [264, 265, 268, 269, 270, 271], gOf (σB { B := c2379 } lf.S) (c2361.envAt cd g st.data) j = g j :=
    fun j hj ↦ gOf_same (List.all_eq_true.1 c1 j hj)
  have hB := hA.p.base C
  have hrg : ∀ c < 4, ((c2361.envAt cd g st.data)).regions[26 + c]? = some (g (272 + c), 8) := by
    intro c hc
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have I1 : I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba i (gOf (σB { B := c2379 } lf.S)
      (c2361.envAt cd g st.data)) st'.data := by
    refine hA.p.move h hS8 C (Nat.le_of_lt hi) k hl.1.df (hl.1.kept_ro hA.wf) (hl.1.sameOutside_within hA.wf hw) fun q
        hq ↦ ?_
    obtain ⟨x, hx, c, n, hb, h1, h2⟩ := hq
    rcases List.mem_append.1 hx with hx | hx
    · exact (inLimF h hA rfl rfl hB.base.2.2.2.1 ⟨x, hx, c, n, hb, h1, h2⟩).imp_right .inl
    · obtain ⟨c', hc', rfl⟩ : ∃ c' < 4, x = (26 + c', 0, 8) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
        · exact ⟨3, by decide, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((hrg c' hc').symm.trans hb))
      refine .inr (.inr (.inl ⟨c', hc', i, Nat.le_refl _, hi, ?_⟩))
      rw [h72 c' hc'] at h1 h2
      rw [Sym.inRange_iff (C.slot hc' hi).2]
      dsimp only at h1 h2
      omega
  -- the words
  obtain ⟨-, hcw, -⟩ := MemoryImage.cell_bytes (x := ctx4 a ba wins m0 (g0 22)) hcs hun i
  have ld : ∀ {r o n : Nat} {x : BitVec 64} {v : BitVec 64}, (c2361.envAt cd g st.data).base r = x → WordAt st.data.dmem
    (x + BitVec.ofNat 64 o) 8 v.toNat →
      (Sym.load r o 8).eval (c2361.envAt cd g st.data) = v := fun {r o n x v} hx hw ↦
    (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (v := v.toNat) (by
      show WordAt st.data.dmem ((c2361.envAt cd g st.data).base r + BitVec.ofNat 64 o) 8 _
      rw [hx]; exact hw)).trans (self64 _).symm
  have hv : ∀ c < 4, (if c = 3 then Sym.load 25 0 8 else Sym.load 24 (8 * c) 8).eval (c2361.envAt cd g st.data) = valM a
      c i := fun c hc ↦ by
    have e : valM a c i = kWord (MemoryImage.cellVal (gPowers a.run.span) ((ctx4 a ba wins m0 (g0 22)).cellOf i) c) :=
      MemoryImage.memVal_cell (ctx4 a ba wins m0 (g0 22)) c i
    by_cases h3 : c = 3
    · subst h3
      rw [ite_eq_left rfl]
      refine ld (n := 0) (x := g 267) rfl ?_
      rw [show ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y from fun y ↦ BitVec.add_zero y, h67, ← hA.p.old 22 (by
          decide), e, MemoryImage.cellVal_3]
      exact gpow_words h hB.toBaseE (count_lt (g0 := g0) (ba := ba) (wins := wins) h hi)
    · rw [ite_eq_right h3]
      refine ld (n := 0) (x := g 266) rfl ?_
      have hl24 : ((ctx4 a ba wins m0 (g0 22)).cellOf i).word.toBytes.length = 24 := by
        simp [E.toBytes, LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
      rw [e, MemoryImage.cellVal_lt3 _ #[] _ (by omega), h66]
      refine MemoryImage.wordAt_kBytes fun j hj ↦ ?_
      rw [add_ofNat_add, hcw (8 * c + j) (by rw [hl24]; omega), ← List.getElem?_eq_getElem, MemoryImage.eToBytes_get (by
          omega) hj]
  have hword : ∀ c < 4, WordAt st'.data.dmem (slotM ba wins c i) 8 (valM a c i).toNat := fun c hc ↦ by
    refine wordAt_of_digits (BitVec.isLt _) fun j hj ↦ ?_
    have hm := hl.1.mem (26 + c) _ 8 (hrg c hc) j hj
    have hf := beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 c2 c (List.mem_range.2 hc)) j (List.mem_range.2 hj))
    unfold memByte at hm
    rw [hf] at hm
    rw [← h72 c hc, hm, digit_byte]
    exact congrArg (fun v : BitVec 64 ↦ some (Sym.byteOf v j)) (hv c hc)
  obtain ⟨hmt, -, hpc⟩ := hl
  rw [hs] at hpc
  have E := hA.edge (t := { e := { B := c2379 } }) hmt hpc (hed _ rfl hs) (fresh2_none o1) (fun _ hq ↦
      absurd hq List.not_mem_nil)
    (fun _ hq ↦ absurd hq List.not_mem_nil) (P' := I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba (i + 1))
    fun _ _ _ ↦
      ⟨I1.old, I1.df, I1.past, I1.same, fun c hc j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
        · exact I1.done c hc j h1
        · exact hword c hc⟩
  exact .done _ ⟨_, E, fun c hc ↦ (ks _ (by simp; omega)).trans (G c hc), (ks 264 (by decide)).trans h64,
      (ks 265 (by decide)).trans h65, hi⟩

/-- **After a cell** (2379): the next one, or the end. -/
theorem cell_next (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (H : Wrote4 rt S σ0 T pool wp cell sc a cd tb
    m0
    g0 dS wins b l σ ba i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Head4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba (i + 1) st' ∨
      End4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba st') st := by
  obtain ⟨g, hA, G, h64, h65, hi⟩ := H
  obtain ⟨h24, hlt⟩ := len_ghost h (hA.p.base C)
  have a65 : (Sym.bin .add .W64 (.var 265) (.lit 1)).eval (c2379.envAt cd g st.data) = BitVec.ofNat 64 (i + 1) := by
    show g 265 + BitVec.ofNat 64 1 = _
    rw [h65, ← BitVec.ofNat_add]
  have hlast : nextC.eval (c2379.envAt cd g st.data) = !decide (a.mem.len = i + 1) :=
    congrArg (!·) (eq_eval (E := c2379.envAt cd g st.data) (x := .var 24) (y := .bin .add .W64 (.var 265) (.lit 1)) h24
        a65 hlt (by omega))
  refine AtT.walkB hp hA m5_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  have co := fun {c : SBool} {v : Bool} (hq : lf.conds.contains (c, v) = true) ↦
      mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hq)
  simp only [chkM5, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨ho, hc⟩ := hc
  rcases hlf with ⟨j, hs, hj, hb, -⟩ | ⟨t, hs, ht, hok⟩ | ⟨t, l', hs, -⟩
  · cases hb
  · rcases hc with ⟨hs', c0⟩ | ⟨⟨⟨hs', c0⟩, c1⟩, c2⟩ <;> have hs' := beq_iff_eq.1 hs' <;> have h1 :=
      co c0 <;> rw [hlast] at h1
    · have hbi := Stop.at.inj (hs.symm.trans hs')
      rw [hbi] at ht
      obtain rfl := Option.some.inj ht
      obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2382 } }) ho (.inl hs') rfl
      have E := edge4 h hS8 C hA rfl rfl (by omega) (t := { e := { B := c2382 } }) rfl rfl hs' hok (edge_writes hok) o1
          o2 hl
      rw [← show a.mem.len = i + 1 by simpa using h1] at E
      exact .done _ (.inr ⟨_, E⟩)
    · have hbi := Stop.at.inj (hs.symm.trans hs')
      rw [hbi] at ht
      obtain rfl := Option.some.inj ht
      obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2348 } }) ho (.inl hs') rfl
      have E := edge4 h hS8 C hA rfl rfl (by omega) (t := { e := { B := c2348 } }) rfl rfl hs' hok (edge_writes hok) o1
          o2 hl
      have ks : ∀ j ∈ [264, 268, 269, 270, 271], gOf (σB { B := c2348 } lf.S) (c2379.envAt cd g st.data) j = g j :=
        fun j hj ↦ gOf_same (List.all_eq_true.1 c2 j hj)
      have : ¬ a.mem.len = i + 1 := by simpa using h1
      exact .done _ (.inl ⟨_, E, fun c hc ↦ (ks _ (by simp; omega)).trans (G c hc), (ks 264 (by decide)).trans h64,
          (gOf_some c1).trans a65,
        by omega⟩)
  · rcases hc with ⟨hs', -⟩ | ⟨⟨⟨hs', -⟩, -⟩, -⟩ <;> have hs' := beq_iff_eq.1 hs' <;> rcases hs with hs | hs <;>
      rw [hs'] at hs <;> cases hs

/-- **The loop over a small memory's cells.** -/
theorem cells_run (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (hsm : a.mem.len < 1024) :
    ∀ (k i : Nat) {st : MachineState},
      a.mem.len ≤ i + k →
      Head4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba i st →
      Eventually (step1 Host.exe) (fun st' ↦ End4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba
          st') st := by
  intro k
  induction k with
  | zero =>
    rintro i st hk ⟨g, -, -, -, -, hi⟩
    omega
  | succ k ih =>
    intro i st hk H
    refine (cell_step hp h hS8 C hsm H).bind fun s1 h1 ↦ ?_
    refine (cell_write hp h hS8 C h1).bind fun s2 h2 ↦ ?_
    refine (cell_next hp h hS8 C h2).bind fun s3 h3 ↦ ?_
    rcases h3 with h3 | h3
    · exact ih (i + 1) (by omega) h3
    · exact .done _ h3

end

end

#guard_axioms open4
#guard_axioms cells_run

end ProverAsm.Layout.X64.Build.Back
