module

public import ProverAsm.Layout.X64.Build.Disp.SitesOn
public import ProverAsm.Layout.X64.Build.Back.MemPart
public import ProverAsm.Layout.X64.Build.Back.BcSite
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Run

/-!
# The memory's fill by blocks (D4), 2191 and 2331 to 2382 (x86-64)

- `read4`: the bytes that the closure reads: objects of the frame, the memory's cells, `g_powers`' buffer. `inv4`: its
invariant.
- `inline4`: the closure called directly on all blocks (2331 to 2336). `job4`, `pub4_step`: the dispatch (2191 to 2336).
- `d4_run`: **from the tables' fills' end (2126) to the bytecode counters' start (2382)**, for a memory of `2^κ` cells
and every thread count.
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

/-- The job's objects in the frame. -/
def frE4 : List (Nat × Nat) := [(1344, 32), (2168, 1), (928, 16), (960, 32), (1264, 24)]

/-- `g_powers`' `Vec` in the frame. -/
def wGp : List Write := [⟨0, 1272, 8, .var 26⟩, ⟨0, 1280, 8, .var 22⟩, ⟨0, 1288, 8, .var 26⟩]

end

public section

theorem cols4_get {ba : BufAddrs} {wins : Array Win} {c : Nat} (hc : c < 4) : ((List.range 4).map (colOf ba wins)).getD
    c 0 = colOf ba wins c := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sd Sr Sm : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
    {cd kc κ : Nat}
  {m0 dS d : MachineData} {g0 g g' : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat}
      {σ : RtState} {ba : BufAddrs}
  {A : Cut2} {st st1 : MachineState} {q : BitVec 64}

/-- What the closure reads. -/
theorem reads4 {F gb : BitVec 64} {gpow : Array K}
    (hq : InRegions (memoryImageReads (env4 a ba wins F (proveBuildLoc.exec m0) gb) a.mem gpow) q) :
    (∃ x ∈ frE4, InRange (F + BitVec.ofNat 64 x.1) x.2 q) ∨ InRegions (cellReads a m0) q ∨ InRange gb (8 * gpow.size)
    q := by
  obtain ⟨r, hr, hq⟩ := hq
  simp only [memoryImageReads, env4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hr
  · exact .inl ⟨(1344, 32), by decide, hq⟩
  · exact .inl ⟨(2168, 1), by decide, hq⟩
  · exact .inl ⟨(928, 16), by decide, hq⟩
  · exact .inl ⟨(960, 32), by decide, hq⟩
  · exact .inr (.inl ⟨(proveBuildLoc.exec m0, 32), by simp [cellReads], hq⟩)
  · exact .inr (.inl ⟨(a.pagesBuf, 8 * a.mem.pages.size), by simp [cellReads], hq⟩)
  · exact .inl ⟨(1264, 24), by decide, hq⟩
  · exact .inr (.inr hq)
  · exact .inr (.inl ⟨(addrOf unwrittenCellLabel, 32), by simp [cellReads], hq⟩)
  · exact .inr (.inl ⟨r, List.mem_append_right _ hr, hq⟩)

/-- **The bytes that the closure reads**: in the frame above the words that the site writes, of the memory's cells, or
of `g_powers`' buffer; none is of the windows. -/
theorem read4 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (I : I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0 g d)
    (hq : InRegions (memoryImageReads (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)) a.mem
    (gPowers a.run.span)) q) :
    ((InRange (rspOf m0) 2888 q ∧ (rspOf m0).toNat + 928 ≤ q.toNat) ∨ SrcByte S σ0 T pool wp cell tb sc m0 l σ d q ∨
    InRange (gbOf g0).1
      (gbOf g0).2 q) ∧
      ¬ WinB ba wins (· < 4) q := by
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e : ∀ {x}, x < 2888 → (rspOf m0 + BitVec.ofNat 64 x).toNat = (rspOf m0).toNat + x := fun hx ↦
      toNat_add_ofNat _ _ (by omega)
  have offW : ¬ (σ0.own q ∨ Unm m0 q) → ¬ WinB ba wins (· < 4) q := fun hn hx ↦ by
    obtain ⟨-, -, -, -, -, ho⟩ := C.byte hx
    exact hn ho
  rcases reads4 hq with ⟨x, hx, hq⟩ | hq | hq
  · have hx2 : x.1 + x.2 ≤ 2888 ∧ 928 ≤ x.1 ∧ 0 < x.2 := by
      have : ∀ x ∈ frE4, x.1 + x.2 ≤ 2888 ∧ 928 ≤ x.1 ∧ 0 < x.2 := by decide
      exact this x hx
    have hr := (Sym.inRange_iff (by rw [e (by omega)]; omega)).1 hq
    rw [e (by omega)] at hr
    refine ⟨.inl ⟨(frame_iff h).2 (by omega), by omega⟩, fun hc ↦ ?_⟩
    obtain ⟨-, -, -, -, -, ho⟩ := C.byte hc
    exact (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) ho)).1
        (h.frame.inFrag_iff.2 (by omega))
  · have K := (cell_src h hS8 I.past hq).1
    exact ⟨.inr (.inl K), offW K.own⟩
  · have hB := I.base C
    have hs : InRange (gbOf g0).1 (gbOf g0).2 q := by
      show InRange (g0 22) (8 * (g0 26).toNat) q
      rw [← I.old 26 (by decide), span_eq h hB.base]
      rwa [show (gPowers a.run.span).size = a.run.span from Array.size_ofFn] at hq
    exact ⟨.inr (.inr hs), C.off (x := gbOf g0) (by simp) hs⟩

/-- Such a byte is data memory and off the stack below the frame. -/
theorem read4_mem (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (I : I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0 g d)
    (hq : MemoryImageJ (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)) a.mem (gPowers a.run.span) a.mem.len
    q) :
    (d.dmem.get? q).isSome ∧ ¬ scratchRet m0 S q := by
  have own : ∀ {x : BitVec 64 × Nat}, x ∈ blocksE g0 ba b → InRange x.1 x.2 q → (d.dmem.get? q).isSome ∧
      ¬ scratchRet m0 S q := fun hx hq ↦ by
    obtain ⟨b1, b2, -⟩ := C.bufs.byte hx hq
    exact ⟨BarFix.mapped (I.past.rt.1.2.1.2.2 _ b1).1 hq,
      (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) b2)).2.2⟩
  obtain ⟨r, hr, hin⟩ := hq
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc0
    have hc := List.mem_range.1 hc
    obtain ⟨x, -, hx, -, hxq, -⟩ := C.byte (q := q) ⟨c, hc, by rw [C.lens c hc]; exact hin⟩
    exact own hx hxq
  · rcases (read4 h hS8 C I ⟨r, hr, hin⟩).1 with ⟨hf, hlo⟩ | K | hgb
    · have hfr := (frame_iff h).1 hf
      refine ⟨(I.past.inFrag h hS8 (h.frame.inFrag_iff.2 (by omega))).2.2, fun hs ↦ ?_⟩
      have h1 := h.rtPre.1.1
      unfold scratchRet at hs
      rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1] at hs
      omega
    · exact ⟨K.job.mapped, K.stack⟩
    · exact own List.mem_cons_self hgb

/-- **The closure's invariant** at a cut that knows its environment's words. -/
theorem inv4 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (hA : AtT cd m0 A (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0) g st)
    (h0 : A.rs[0]? = some (17, 2888 + 8))
      (h1 : A.rs[1]? = some (18, 296))
    (hw : ∀ w ∈ wM ++ wE4 ++ wGp, w ∈ A.words) (G : G4 wins ba g) :
    MemoryImageInv (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)) a.mem (gPowers a.run.span) a.mem.len
        st.data.dmem := by
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e : ∀ {x}, x < 2888 → (rspOf m0 + BitVec.ofNat 64 x).toNat = (rspOf m0).toNat + x := fun hx ↦
      toNat_add_ofNat _ _ (by omega)
  have r0 : (A.envAt cd g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA h0 st.data
  have wd : ∀ {c : Nat} {v : Sym} {x : BitVec 64}, (⟨0, c + 8, 8, v⟩ : Write) ∈ wM ++ wE4 ++ wGp →
      v.eval (A.envAt cd g st.data) = x →
      WordAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 c) 8 x.toNat := fun {c v x} hm hv ↦ by
    have := D1.word_at hA (hw _ hm) r0 hv
    rwa [Fragment.fragBase_add m0 (by omega), Nat.add_sub_cancel] at this
  have pt : ∀ {c : Nat}, (Sym.ptr 0 ((c + 8 : Nat) : Int)).eval (A.envAt cd g st.data) = rspOf m0 + BitVec.ofNat 64 c :=
      fun {c} ↦ by
    show (A.envAt cd g st.data).base 0 + BitVec.ofInt 64 ((c + 8 : Nat) : Int) = _
    rw [r0, BitVec.ofInt_natCast, Fragment.fragBase_add m0 (by omega), Nat.add_sub_cancel]
  have up : ∀ {c k n : Nat}, WordAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 (c + k)) 8 n → WordAt st.data.dmem
    (rspOf m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 k) 8 n :=
    fun {c k n} hw ↦ by rw [add_ofNat_add]; exact hw
  have I := hA.p
  have hB := I.base C
  have hs : (g 26).toNat = a.run.span := span_eq h hB.base
  have h22 : g 22 = g0 22 := I.old 22 (by decide)
  have hspan : a.run.span < 2 ^ 61 := hs ▸ hB.base.2.2.2.2.2.1
  have hgsz : (gPowers a.run.span).size = a.run.span := Array.size_ofFn
  have hgE : gbOf g0 ∈ blocksE g0 ba b := List.mem_cons_self
  have hsp0 : 0 < a.run.span := Nat.lt_of_le_of_lt (Nat.zero_le _) (count_lt (g0 := g0) (ba := ba) (wins := wins) h
      C.pos)
  have hgm := I.past.rt.1.2.1.2.2 _ (C.bufs.fresh _ hgE (by
      show 0 < 8 * (g0 26).toNat; rw [← I.old 26 (by decide), hs]; omega)).1
  obtain ⟨hcs, hun⟩ := cells_at h hS8 I.past
  obtain ⟨-, hqn, -, hq4⟩ := C.stack
  have hnwc : ∀ c < 4, NoWrap (colOf ba wins c) (8 * a.mem.len) := fun c hc ↦ by
    have := hq4 c hc
    have := C.pos
    unfold NoWrap colOf
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have hw16 : WordAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 2168) 8 16 := wd (c := 2168) (v := .lit 16) (by decide)
      rfl
  have exb : (Sym.ptr 1 0).eval (A.envAt cd g st.data) = proveBuildLoc.exec m0 := by
    show (A.envAt cd g st.data).base 1 + BitVec.ofInt 64 0 = _
    have : (A.envAt cd g st.data).base 1 = g 18 := by
      have hr : (A.regions g)[1]? = some (g 18, 296) := by rw [Cut.regions_get, h1]; rfl
      exact Env.base_eq hr
    rw [this, hB.base.2.1]
    exact BitVec.add_zero _
  have hvec : VecAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 1264) (g0 22) (gPowers a.run.span).size := by
    rw [hgsz]
    have w1 := wd (c := 1264) (v := .var 26) (x := g 26) (by decide) rfl
    have w2 := wd (c := 1272) (v := .var 22) (x := g 22) (by decide) rfl
    have w3 := wd (c := 1280) (v := .var 26) (x := g 26) (by decide) rfl
    rw [hs] at w1 w3
    rw [h22] at w2
    refine ⟨a.run.span, ProverAsm.Bus.X64.usizeAt_of_wordAt w1 (by omega), ProverAsm.Bus.X64.usizeAt_of_wordAt
        (up (c := 1264) (k := 8) w2)
      (BitVec.isLt _),
      ProverAsm.Bus.X64.usizeAt_of_wordAt (up (c := 1264) (k := 16) w3) (by omega), Nat.le_refl _, by
          omega, hgm.2.2.1, ?_⟩
    have := hB.base.2.2.2.2.2.2
    rwa [h22] at this
  have hks := gpow_ks h hB.toBaseE (by
      show NoWrap (g 22) (8 * (g 26).toNat); rw [h22, I.old 26 (by decide)]; exact hgm.2.1)
  rw [h22] at hks
  refine ⟨(wd (c := 1344) (v := .ptr 1 0) (by decide) exb), up (c := 1344) (k := 8) (wd (c := 1352) (v := .ptr 0 2176)
      (by decide) (pt (c := 2168))),
    up (c := 1344) (k := 16) (wd (c := 1360) (v := .ptr 0 936) (by decide) (pt (c := 928))),
    up (c := 1344) (k := 24) (wd (c := 1368) (v := .ptr 0 968) (by decide) (pt (c := 960))), ?_, wd (c := 928) (v :=
        .ptr 0 2176) (by decide)
      (pt (c := 2168)),
    up (c := 928) (k := 8) (wd (c := 936) (v := .ptr 0 1272) (by decide) (pt (c := 1264))), rfl, fun c hc ↦
        ?_, hcs, hvec, hks, hun, fun c hc ↦ ?_,
      ?_, ?_, fun r hr ↦ ?_⟩
  · refine wordAt_of_digits (by decide) fun j hj ↦ ?_
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    exact hw16.byte (by decide)
  · show WordAt st.data.dmem (off (rspOf m0 + BitVec.ofNat 64 960) (8 * c)) 8 (((List.range 4).map (colOf ba wins)).getD
      c 0).toNat
    rw [cols4_get hc]
    refine up (c := 960) (k := 8 * c) (wd (c := 960 + 8 * c) (v := .var (268 + c)) ?_ (G c hc))
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
    have hc' := List.mem_range.1 hc'
    refine ⟨fun i hi ↦ ?_, hnwc c hc'⟩
    obtain ⟨x, -, -, x1, x2, -⟩ := C.byte (q := colOf ba wins c + BitVec.ofNat 64 i) ⟨c, hc', by
        rw [C.lens c hc']; exact inR _ hi⟩
    exact BarFix.mapped (I.past.rt.1.2.1.2.2 _ x1).1 x2
  · -- the columns are pairwise apart
    change List.Pairwise _ (((List.range 4).map (colOf ba wins)).map _)
    rw [List.map_map, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro c c' hc hc' hlt
    have hc := List.mem_range.1 hc
    have hc' := List.mem_range.1 hc'
    refine @ProverX64V3Clmul.Trace.apart_of_not_inRange _ _ _ _ (by have := C.pos; show 0 < 8 * _; omega)
      (by have := C.pos; show 0 < 8 * _; omega) fun k hk hin ↦ ?_
    exact C.win_ne hc' hc (by omega) (inR _ hk) hin
  · intro q ⟨r, hr, hq⟩ hx
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc0
    have hc := List.mem_range.1 hc
    exact (read4 h hS8 C I hx).2 ⟨c, hc, by rw [C.lens c hc]; exact hq⟩
  · have fr : ∀ {c n : Nat}, c + n ≤ 2888 → NoWrap (rspOf m0 + BitVec.ofNat 64 c) n := fun {c n} hc ↦ by
      by_cases h0 : c < 2888
      · unfold NoWrap; rw [e h0]; omega
      · unfold NoWrap; have := (rspOf m0 + BitVec.ofNat 64 c).isLt; omega
    simp only [memoryImageReads, env4, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hr
    iterate 4 exact fr (Nat.le_of_ble_eq_true rfl)
    · exact hcs.1
    · exact hcs.2.2.2.1
    · exact fr (Nat.le_of_ble_eq_true rfl)
    · show NoWrap (g0 22) (8 * (gPowers a.run.span).size)
      rw [hgsz, ← hs, I.old 26 (by decide)]
      exact hgm.2.1
    · exact (h.regions.2.1 (addrOf unwrittenCellLabel, 32) (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.2 ⟨(unwrittenCellLabel, List.replicate 32 0),
        by simp [buildTables, unwrittenCellTables], rfl⟩)))).1.1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      exact (hcs.2.2.2.2 p (List.mem_range.1 hp)).2.2.2.1

/-- The counts are in bounds, no page is null. -/
theorem bound4 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) :
    MemoryImage.CountsBound a.mem (gPowers a.run.span) a.mem.len ∧
    ∀ p < a.mem.pages.size, (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)).pages p ≠ 0 :=
  ⟨MemoryImage.countsBound_of_run (r := a.run) (Nat.le_refl _) h.counts, fun p hp e ↦ (h.args.1.1.2.2.2.2 p hp).2.2.1
    (by rw [show a.pages p = 0 from e]; rfl)⟩

/-- A byte of the closure's columns is of the windows. -/
theorem col_win
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (hq : InColumns ((List.range 4).map (colOf ba wins)) a.mem.len q) : WinB ba wins (· < 4) q := by
  obtain ⟨c0, hc0, hq⟩ := hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc0
  have hc := List.mem_range.1 hc
  exact ⟨c, hc, by rw [C.lens c hc]; exact hq⟩

/-- **The inline fill**: the closure on all blocks (2331 to 2336). -/
theorem inline4 (hp : PlacedBut 2656 code cd) (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code kc)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S) (hSm : Sm + 480 ≤ Sr)
    (hcpy : MemcpySpec rt Sm)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (H : Blocks4 rt S σ0 T pool wp cell sc a cd tb
    m0 g0 dS wins b l σ ba c2331
      st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g, AtT cd m0 c2336 (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ
        ba a.mem.len) g st') st := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨hle, g, hA, G, h76⟩ := H
  have hinv := inv4 h hS8 C hA rfl rfl (by decide +kernel) G
  obtain ⟨hcb, hpz⟩ := bound4 (ba := ba) (wins := wins) (g0 := g0) h
  have hB := hA.p.base C
  have hlt := (len_ghost h hB).2
  refine AtT.walkB hp hA m6_ok hA.pc hA.m fun lf hc hlf st1 hl ↦ ?_
  simp only [chkM6, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hs', rsp⟩, rdi⟩, rsi⟩, rdx⟩, hw⟩, hrs⟩, ho⟩ := hc
  have hs' := beq_iff_eq.1 hs'
  have ho : ∀ q ∈ σB { B := c2336, call := some memoryImageTrampoline } lf.S, 264 ≤ q.1 := fun q hq ↦
      of_decide_eq_true (List.all_eq_true.1 ho q hq)
  have hok : callT c2331 limF { e := { B := c2336, call := some memoryImageTrampoline } } lf.S = true := by
    rcases hlf with ⟨j, hs, -, hb, -⟩ | ⟨t, hs, -, -⟩ | ⟨t, l', hs, -, ht, -, hok⟩
    · cases hb
    · rw [hs'] at hs; cases hs
    · have hi : t.e.B.i = 2336 := by
        rcases hs with hs | hs <;> rw [hs'] at hs
        · exact (Stop.call.inj hs).2.symm
        · cases hs
      rw [hi] at ht
      obtain rfl := Option.some.inj ht
      exact hok
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hs'] at hpc
  have hk := hm.kept_ro hA.wf
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA rfl hm (beq_iff_eq.1 rsp)
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.base.2.2.2.1
  have r0 : (c2331.envAt cd g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl st.data
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have h8 := h.frame.1
  have hfb := Fragment.fragBase_toNat (m := m0) h8
  -- the walk writes the return address only
  have hso := hm.sameOutside_within hA.wf hw
  have hret : ∀ {q}, InLim (c2331.envAt cd g st.data) [(0, 0, 8)] q → scratchRet m0 S q :=
      fun {q} ⟨x, hx, c, n, hb, h1, h2⟩ ↦ by
    obtain rfl := List.mem_singleton.1 hx
    have hr0 := Fragment.region0 hA rfl st.data
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hr0.symm.trans hb))
    have h1' := h.rtPre.1.1
    unfold scratchRet
    rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1']; omega), Fragment.sub_toNat h1']
    dsimp only at h1 h2
    omega
  have I1 := hA.p.move h hS8 C (Nat.zero_le _) (g' := g) (fun _ _ ↦ rfl) hm.df hk hso fun q hq ↦
      .inr (.inr (.inr (hret hq)))
  have hpre := I1.past.pre h hSr hrsp1
  have scS : ∀ {q}, scratchRet st1.data Sr q → scratchRet m0 S q := fun hq ↦ Fragment.callee_scratchRet h.rtPre.1 hSr
      hrsp1 hq
  have hinv1 : MemoryImageInv (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)) a.mem (gPowers a.run.span)
      a.mem.len st1.data.dmem :=
    MemoryImage.memoryImageInv_of_mapped hinv (fun q hq ↦ hso q fun hx ↦
      (read4_mem h hS8 C hA.p (by obtain ⟨r, hr, hin⟩ := hq; exact ⟨r, List.mem_append_right _ hr, hin⟩)).2 (hret hx))
          fun q hq ↦ hk q
        (read4_mem h hS8 C hA.p hq).1
  have rg : ∀ {x : Reg64} {v : Sym}, (lf.S.reg x == some v) = true → reg st1.data x = v.eval (c2331.envAt cd g st.data)
      := fun hx ↦ hm.regs _ _
    (beq_iff_eq.1 hx)
  have hq0 : 0 < a.mem.len / 1024 := Nat.div_pos hle (by decide)
  obtain ⟨hnwc, hpwc, -⟩ := hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine (hA.call (t := { e := { B := c2336, call := some memoryImageTrampoline } }) (P' := I4 rt S σ0 T pool wp cell sc
      a tb m0 g0 dS wins b l σ ba
    a.mem.len)
    hm hok hpc rfl (Pc := (· = st1.data)) (Qc := fun m d ↦ SameOutside (wordsEff ((List.range 4).map (colOf ba wins))
        1024 a.mem.len
      (MemoryImage.memVal a.mem (gPowers a.run.span)) ⟨0, a.mem.len / 1024, 0⟩ m.dmem) d.dmem (scratch m Sr) ∧
          Saved m d ∧ d.df = false)
        (fun m hm1 ↦ ?_) rfl
      fun st2 hq ↦ ?_).mono fun _ ⟨g', _, hA'⟩ ↦ ⟨g', hA'⟩
  · -- the closure's contract
    subst hm1
    -- its columns are of live blocks, which the runtime does not own; its stack neither
    have hown : ∀ q, InColumns ((List.range 4).map (colOf ba wins)) a.mem.len q → ¬ σ.own q := fun q hq ↦ by
      obtain ⟨x, -, -, x1, x2, -⟩ := C.byte (col_win C hq)
      obtain ⟨i, hi, rfl⟩ := inRange_eq x2
      exact hpre.2.2.1.1 x x1 i hi
    have hdr : DataRule rt (fun q ↦ InColumns ((List.range 4).map (colOf ba wins)) a.mem.len q ∨
        scratchRet st1.data Sr q) st1.data :=
      .of_inv (.of (by rw [hrsp1, hfb]; have := h.2.1; omega) (hm.df.trans hA.p.df)) hpre.2.1
        fun p hp ↦ hp.elim (hown p) (hpre.2.2.2.1 p)
    refine (MemoryImage.memoryImage_call hpC hSm hcpy (y := env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22))
      (c := ⟨0, a.mem.len / 1024, 0⟩) hq0 (Nat.le_refl _)
      hcb hpz ?_ ?_ ?_ hpre.1 (fun p hp hj ↦ ?_) hinv1 hdr ⟨(hpre.2.2.2.2.1.1 "memcpy" (by decide)).1,
        (hpre.2.2.2.2.1.1 "memcpy" (by decide)).2.1⟩
      fun q hq ↦ ?_).mono fun st2 ⟨e1, e2, e3, e4, e5⟩ ↦ ⟨e1, e2, e3, e4, e5⟩
    · rw [rg rdi]
      show (c2331.envAt cd g st.data).base 0 + BitVec.ofInt 64 1352 = _
      rw [r0, show BitVec.ofInt 64 1352 = BitVec.ofNat 64 1352 from rfl, Fragment.fragBase_add m0 (by decide)]
      rfl
    · rw [rg rsi]; rfl
    · rw [rg rdx]
      show (g 276).toNat = _
      rw [h76]
      exact mod64 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt)
    · exact (read4_mem h hS8 C hA.p hj).2 (scS hp)
    · rcases hq with hq | hq
      · obtain ⟨x, -, -, x1, x2, -⟩ := C.byte (col_win C hq)
        exact gotApart_byte (hpre.2.2.2.2.1.2.1 x x1) x2
      · intro l' hl' i hi hx
        obtain ⟨j, hj, he⟩ := inRange_eq hx
        obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
        rw [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero q] at he
        exact hpre.2.2.2.2.2 l' hl' i hi (he ▸ hq)
  -- after it
  obtain ⟨hE, hsv, hdf⟩ := hq
  have hcs : a.mem.len / 1024 * 1024 = a.mem.len := Nat.div_mul_cancel (show 1024 ∣ a.mem.len from block_dvd C.κ hle)
  have nw : ∀ c ∈ (List.range 4).map (colOf ba wins), NoWrap c (8 * a.mem.len) := fun c hc ↦ (hnwc c hc).2
  have scS' : ∀ {q}, scratch st1.data Sr q → scratchRet m0 S q := fun hq ↦
      scS (ProverX64V3Clmul.Trace.scratchRet_of_scratch hq)
  have hs2 : SameOutside st1.data.dmem st2.data.dmem fun q ↦ WinB ba wins (· < 4) q ∨ scratch st1.data Sr q :=
      fun q hq ↦
    (hE q fun h ↦ hq (.inr h)).trans (get?_wordsEff_not nw _ _ fun k hk ↦ hq (.inl (col_win C (wordsW_col ⟨k, hk⟩))))
  refine ⟨_, hs2, fun q _ hmq ↦ hsv.2 q hmq, hsv.1, fun r c n hr i hi hW ↦ ?_, fresh2_none hrs, fun _ hq ↦
      absurd hq List.not_mem_nil,
    fun _ hq ↦ absurd hq List.not_mem_nil, ?_⟩
  · -- a region of the cut holds no byte of the windows or of the callee's stack
    exfalso
    rcases reg_cls hA rfl rfl hB hr hi with hx | ⟨x, hx, hin⟩
    · obtain ⟨k1, k2, k3⟩ := keep_off h hS8 hx
      rcases hW with hW | hW
      · obtain ⟨-, -, -, -, -, hown⟩ := C.byte hW
        exact hown.elim k1 fun hu ↦ unm_none hu k2
      · exact k3 (Fragment.callee_scratch h.rtPre.1 hSr hrsp1 hW).1
    · rw [show keptB g = keptB g0 by
        unfold keptB gbOf
        rw [hA.p.old 22 (by decide), hA.p.old 26 (by decide), hA.p.old 98 (by decide), hA.p.old 99 (by decide),
            hA.p.old 173 (by decide)]] at hx
      rcases hW with hW | hW
      · exact C.off hx hin hW
      · exact (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T)
          (C.bufs.byte (List.mem_append_left (ba.blocks b) hx) hin).2.1)).2.2 (scS' hW)
  · refine I4.ghost (g := g) ?_ fun j hj ↦ ?_
    · have I2 := I1.move h hS8 C (Nat.zero_le _) (g' := g) (fun _ _ ↦ rfl) (hdf.trans I1.df.symm) hsv.2 hs2 fun q hq ↦
        by
        rcases hq with hq | hq
        · obtain ⟨c, hc, i, hi, hq⟩ := C.win_iff.1 hq
          exact .inr (.inr (.inl ⟨c, hc, i, Nat.zero_le _, hi, hq⟩))
        · exact .inr (.inr (.inr (scS' hq)))
      refine ⟨I2.old, I2.df, I2.past, I2.same, fun c hc i hi ↦ wordAt_of_digits (BitVec.isLt (valM a c i)) fun j hj ↦
          ?_⟩
      have hin : InRange (slotM ba wins c i) 8 (slotM ba wins c i + BitVec.ofNat 64 j) := inR _ hj
      obtain ⟨-, -, -, -, -, hown⟩ := C.byte (C.win_iff.2 ⟨c, hc, i, hi, hin⟩)
      have hns : ¬ scratch st1.data Sr (slotM ba wins c i + BitVec.ofNat 64 j) := fun hx ↦
        (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) hown)).2.2
            (scS' hx)
      have hoff : colOff ((List.range 4).map (colOf ba wins)) c (slotM ba wins c i + BitVec.ofNat 64 j) = 8 * i + j :=
          by
        unfold colOff slotM
        rw [cols4_get hc, add_ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        have := C.stack.2.2.1
        have := C.stack.2.2.2 c hc
        exact Nat.mod_eq_of_lt (by omega)
      refine (hE _ hns).trans ((get?_wordsEff_of nw hpwc _ _ (k := c) ⟨by simpa using hc, by
          rw [hoff]; show 8 * (0 * 1024) ≤ _; omega, by
        rw [hoff]
        show _ < 8 * min (a.mem.len / 1024 * 1024) a.mem.len
        rw [hcs, Nat.min_self]
        omega⟩).trans ?_)
      rw [wordsByte, hoff, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]
      rfl
    · exact (gC_gok _ _ _ _ _ j rfl).trans (gOf_low ho _ hj)

/-- **The job at D4's site.** -/
theorem job4 (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code kc) (h : BuildPreAt .none rt₀ S σ0 T pool wp
    cell tb sc
    proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hd : DrainSpecMachine rt Sd cell sc.off) (hSd : rt.budget + 480 ≤ Sd)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (hA : AtT cd m0 c2191 (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0) g st) (G : G4 wins ba g)
    (h76 : g 276 = BitVec.ofNat 64 (a.mem.len / 1024)) (hle : 1024 ≤ a.mem.len) :
    Disp.JobAt site4 rt S σ0 T pool wp cell sc m0 l (freed1 a) σ Sd (memoryImageJob (rspOf m0 + BitVec.ofNat 64 1344)
      (addrOf memoryImageVtableLabel) a.mem.len)
      (MemoryImageJ (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)) a.mem (gPowers a.run.span) a.mem.len)
      (fun _ q ↦ InRegions (memoryImageReads (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)) a.mem
          (gPowers a.run.span)) q ∨ CallGot q)
      (wordsW ((List.range 4).map (colOf ba wins)) 1024 a.mem.len)
      (wordsEff ((List.range 4).map (colOf ba wins)) 1024 a.mem.len (MemoryImage.memVal a.mem (gPowers a.run.span)))
          (WinB ba wins (· < 4))
        (fun _ ↦ False) st.data := by
  have hinv := inv4 h hS8 C hA rfl rfl (by decide +kernel) G
  obtain ⟨hcb, hpz⟩ := bound4 (ba := ba) (wins := wins) (g0 := g0) h
  have I := hA.p
  have hlt := (len_ghost h (I.base C)).2
  have hrbx : (reg st.data .rbx).toNat = a.mem.len / 1024 := by
    rw [show reg st.data .rbx = g 276 from hA.m.regs .rbx (.var 276) rfl, h76,
        mod64 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt)]
  have hby : ∀ q, MemoryImageJ (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)) a.mem (gPowers a.run.span)
      a.mem.len q →
      JobByte S σ0 T pool wp cell sc m0 l σ st.data q ∧ ¬ FrW site4 (rspOf m0) q := fun q ⟨r, hr, hin⟩ ↦ by
    have own : ∀ {x : BitVec 64 × Nat}, x ∈ blocksE g0 ba b → InRange x.1 x.2 q → JobByte S σ0 T pool wp cell sc m0 l σ
        st.data q ∧ ¬ FrW site4
      (rspOf m0) q :=
      fun {x} hx hq ↦ by
        obtain ⟨b1, b2, -⟩ := C.bufs.byte hx hq
        obtain ⟨j1, j2⟩ := JobByte.block h hS8 I.past b1 (C.lines x hx) hq b2
        exact ⟨j1, fun hx ↦ j2 (frW_frame site4_ok hx)⟩
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc0
      have hc := List.mem_range.1 hc
      obtain ⟨x, -, hx, -, hxq, -⟩ := C.byte (q := q) ⟨c, hc, by rw [C.lens c hc]; exact hin⟩
      exact own hx hxq
    · rcases (read4 h hS8 C I ⟨r, hr, hin⟩).1 with ⟨hf, hlo⟩ | K | hgb
      · refine ⟨JobByte.frame h hS8 I.past hf, fun ⟨s, hs, hx⟩ ↦ ?_⟩
        have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
        have hs2 : s.1 + s.2 ≤ 928 := by
          have : ∀ s ∈ site4.frW, s.1 + s.2 ≤ 928 := by decide
          exact this s hs
        have e : (rspOf m0 + BitVec.ofNat 64 s.1).toNat = (rspOf m0).toNat + s.1 := toNat_add_ofNat _ _ (by omega)
        rw [Sym.inRange_iff (by rw [e]; omega), e] at hx
        omega
      · exact ⟨K.job, fun hx ↦ K.frame (frW_frame site4_ok hx)⟩
      · exact own List.mem_cons_self hgb
  have hinvm : ∀ {m : MachineData}, (∀ q, MemoryImageJ (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)) a.mem
    (gPowers a.run.span) a.mem.len q → m.dmem.get? q = st.data.dmem.get? q) →
      MemoryImageInv (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)) a.mem (gPowers a.run.span) a.mem.len
          m.dmem := fun hag ↦
    MemoryImage.memoryImageInv_of_mapped hinv (fun q ⟨r, hr, hin⟩ ↦ hag q ⟨r, List.mem_append_right _ hr, hin⟩) fun q
        hq ↦
      by rw [hag q hq]; exact (hby q hq).1.mapped
  have colJ : ∀ {q}, InColumns ((List.range 4).map (colOf ba wins)) a.mem.len q →
      MemoryImageJ (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0)
    (g0 22)) a.mem (gPowers a.run.span) a.mem.len q :=
    fun ⟨c, hc, hq⟩ ↦ ⟨_, List.mem_append_left _ (List.mem_map_of_mem hc), hq⟩
  exact
    { data := rfl
      vtable := rfl
      tasks := hrbx.symm
      small := by
        show a.mem.len / 1024 < _
        have := C.stack.2.2.1
        have := C.stack.2.2.2 0 (by decide)
        omega
      byte := hby
      reads := fun c q _ hq ↦ hq.imp_left fun ⟨r, hr, hin⟩ ↦ ⟨r, List.mem_append_right _ hr, hin⟩
      writes := fun c q _ hq ↦ ⟨colJ (wordsW_col hq), col_win C (wordsW_col hq)⟩
      wr := fun q hq ↦ .inl (C.loose hq)
      run := fun hDA hag _ hJ ↦ MemoryImage.memoryImage_dispatch hpC hd hSd (y := env4 a ba wins (rspOf m0)
          (proveBuildLoc.exec m0) (g0 22)) hcb hpz
        hDA (hinvm hag) hJ
      loc := fun hend hag q h1 h2 ↦
        (MemoryImage.memoryImage_end (hinvm hag) (block_dvd C.κ hle) hend).2 q h1 fun hc ↦ h2 (col_win C hc) }

/-- **The publication, the dispatch and the release** (2191 to 2336). -/
theorem pub4_step (hp : PlacedBut 2656 code cd) (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code kc)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hSd480 : rt.budget + 480 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hT : 2 ≤ T) (C : C4 Q rt S σ0 T pool wp cell
    sc
    a cd tb m0 κ g0 dS wins b l σ
      ba)
    (H : Blocks4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba c2191 st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g, AtT cd m0 c2336 (fun g d ↦ ∃ l σ, C5 Q rt S σ0 T pool wp cell sc a cd tb
        m0 κ g d wins b l σ ba) g st')
      st := by
  obtain ⟨hle, g, hA, G, h76⟩ := H
  have hS8 : 8 ≤ S := by omega
  have I := hA.p
  have hJ := job4 hpC h hS8 hd hSd480 C hA G h76 hle
  have hinv := inv4 h hS8 C hA rfl rfl (by decide +kernel) G
  have hrsp := D2.rsp_cut hA rfl rfl
  have f1 : ∀ b ∈ freed1 a, b ∈ a.taken := C.past.sub
  refine (site_runB site4_ok site4_on hp h hT (tr := memoryImageTrampoline) (by decide +kernel) I.past hA.pc hrsp I.df hSd hbud
    ProverX64V3Clmul.Trace.Append.Body.stopsOk_false rfl hJ).mono fun e he ↦ ?_
  rcases he with hx | ⟨σ1, l1, E⟩
  · exact hx.elim
  have colO : ∀ {q}, WinB ba wins (· < 4) q → LooseF σ0 T sc (freed1 a) m0 q := fun hq ↦ C.loose hq
  have hl1 := E.lines fun i hi q hq hw ↦ (word_firm h hi (.inl hq)).2 (loose_mono f1 (colO hw))
  -- a byte of a block of the build
  have hbB : ∀ {x}, x ∈ blocksE g0 ba b → ∀ {q}, InRange x.1 x.2 q → JobByte S σ0 T pool wp cell sc m0 l σ st.data q ∧
      ¬ FrW site4 (rspOf m0) q :=
    fun {x} hx {q} hq ↦ by
      obtain ⟨b1, b2, -⟩ := C.bufs.byte hx hq
      obtain ⟨j1, j2⟩ := JobByte.block h hS8 I.past b1 (C.lines x hx) hq b2
      exact ⟨j1, fun hx ↦ j2 (frW_frame site4_ok hx)⟩
  have hw : ∀ c < 4, ∀ i < a.mem.len, WordAt e.data.dmem (slotM ba wins c i) 8 (valM a c i).toNat := fun c hc i hi ↦ by
    obtain ⟨m, m', hend, hag, hho, hst⟩ := E.ends
    have hin : ∀ j < 8, MemoryImageJ (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)) a.mem
        (gPowers a.run.span) a.mem.len
        (colOf ba wins c + BitVec.ofNat 64 (8 * i + j)) := fun j hj ↦
      ⟨(colOf ba wins c, 8 * a.mem.len), List.mem_append_left _
          (List.mem_map_of_mem (List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩)), inR _
        (by omega)⟩
    have hm := MemoryImage.memoryImageInv_of_mapped hinv (d' := m.dmem) (fun q ⟨r, hr, hin⟩ ↦
        hag q ⟨r, List.mem_append_right _ hr, hin⟩)
      fun q hq ↦ by rw [hag q hq]; exact (hJ.byte q hq).1.mapped
    have hx := (MemoryImage.memoryImage_end hm (block_dvd C.κ hle) hend).1 c hc i hi
    rw [show (env4 a ba wins (rspOf m0) (proveBuildLoc.exec m0) (g0 22)).cols.getD c 0 = colOf ba wins c from cols4_get
        hc] at hx
    refine (hx fun j hj ↦ hho _ (hin j hj)).of_agree fun j hj ↦ ?_
    rw [add_ofNat_add]
    exact hst _ (hin j hj)
  have hPB : ∃ l σ, C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g e.data wins b l σ ba :=
    ⟨l1, σ1, C.done I.old E.df E.past (fun x hx hx0 ↦ E.live x (C.bufs.fresh x hx hx0).1 (C.lines x hx))
      (fun x hx i hi ↦ by rw [hl1 i hi]; exact C.lines x hx i hi)
      (fun x hx q hq hn ↦ (E.same q (hbB hx hq).1 hn (hbB hx hq).2).trans (I.same x hx q hq hn)) hw⟩
  refine ⟨g, site_cut h hS8 (B := c2336) (hA.words (ws := c2336.words) (by decide +kernel)) I.past E hJ.wr
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl (by decide) (by decide) (by decide +kernel) (fun p hp ↦ ?_) (fun r c n hc i hi ↦ ?_) hPB⟩
  · have r0 : (c2191.envAt cd g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl st.data
    have rel : ∀ {x : Reg64} {c : Nat} {v : Sym}, (x, .rel c) ∈ site4.regs → c + 8 < 2888 → (⟨0, c + 8, 8, v⟩ : Write) ∈
        c2191.words →
        reg e.data x = v.eval (c2191.envAt cd g st.data) := fun {x c v} hx hc hm ↦ by
      refine (E.regs (x, .rel c) hx).trans ?_
      have hw := D1.word_at hA (r := 0) (o := c + 8) (v := v) hm r0 rfl
      rw [Fragment.fragBase_add m0 (by omega), Nat.add_sub_cancel] at hw
      exact (congrArg (BitVec.ofNat 64) hw.2).trans (self64 _).symm
    simp only [c2336, regsM, cutK, laterC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine E.rsp.trans (hrsp.symm.trans ?_)
      exact hA.m.regs .rsp (.ptr 0 8) rfl
    · exact rel (x := .r14) (c := 128) (v := inTaskS) (by simp [site4]) (by decide) (by decide +kernel)
    · exact rel (c := 72) (v := .ptr rD 0) (by simp [site4]) (by decide) (by decide +kernel)
    · exact (E.regs (.r13, .kept) (by simp [site4])).trans (hA.m.regs .r13 (.ptr 0 1272) rfl)
    · exact rel (c := 80) (v := .ptr (rD + 3) 0) (by simp [site4]) (by decide) (by decide +kernel)
  · rcases reg_cls hA rfl rfl (I.base C) hc hi with hx | ⟨x, hx, hin⟩
    · exact .inl ⟨hx, fun ⟨y, hy, hin⟩ ↦ keep_loose h hS8 hx (.inr ⟨y, f1 y hy, hin⟩), id⟩
    · rw [show keptB g = keptB g0 by
        unfold keptB gbOf
        rw [I.old 22 (by decide), I.old 26 (by decide), I.old 98 (by decide), I.old 99 (by decide), I.old 173 (by
            decide)]] at hx
      exact .inr ⟨(hbB (List.mem_append_left (ba.blocks b) hx) hin).1, C.off hx hin⟩

/-- **From the tables' fills' end (2126) to the bytecode counters' start (2382)**, for a memory of `2^κ` cells and every
thread count, or to a stop in `Stp`.
-/
theorem d4_run {Stp : MachineState → Prop} [PanicOk Stp a] (hp : PlacedBut 2656 code cd)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code kc)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hSd480 : rt.budget + 480 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hSr : Sr + 8 ≤ S) (hSm : Sm + 480 ≤ Sr)
    (hcpy : MemcpySpec rt Sm)
    (hκ : a.mem.len = 2 ^ κ) (hA : AtT cd m0 c2126 (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (fun _ b ↦ b)
    (freed1 a))
    g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ wins b ba g, AtT cd m0 c2382 (fun g d ↦ ∃ l σ,
      C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g d wins b l σ ba) g st') st := by
  have hS8 : 8 ≤ S := by omega
  refine (len_step (Stp := Stp) hp h hS8 hκ hA).bind fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨wins, b, l, σ, ba, C, h1⟩
  · exact .done _ (.inl h1)
  -- a small memory's loop
  have loop : ∀ {s2}, Small4 rt S σ0 T pool wp cell sc a cd tb m0 g st.data wins b l σ ba s2 →
      Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ wins b ba g, AtT cd m0 c2382 (fun g d ↦ ∃ l σ, C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g d wins b l σ ba) g
          st') s2 := fun {s2} h2 ↦ by
    refine (loop_step hp h hS8 C h2).bind fun s3 h3 ↦ ?_
    refine (cells_run hp h hS8 C h2.1 a.mem.len 0 (by omega) h3).mono fun s4 ⟨g', hB⟩ ↦
        .inr ⟨wins, b, ba, g', hB.imp
      (let I := hB.p; ⟨l, σ, C.done I.old I.df I.past (fun x hx hx0 ↦ (C.bufs.fresh x hx hx0).1) C.lines I.same
          I.done⟩)⟩
  have fin : ∀ {s2 g2}, AtT cd m0 c2336 (fun g d ↦ ∃ l σ, C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g d wins b l σ ba)
      g2 s2 →
      Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ wins b ba g, AtT cd m0 c2382 (fun g d ↦ ∃ l σ, C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g d wins b l σ ba) g
          st') s2 := fun h2 ↦
    (blocks_end hp h hS8 h2).mono fun _ ⟨g', h3⟩ ↦ .inr ⟨wins, b, ba, g', h3⟩
  rcases h1 with h1 | h1 | h1 | ⟨hT, h1⟩
  · exact (page_small hp h hS8 C h1).bind fun s2 h2 ↦ loop h2
  · exact loop h1
  · refine (inline4 hp hpC h hSr hSm hcpy C h1).bind fun s2 ⟨g2, h2⟩ ↦ fin (h2.imp
      (let I := h2.p; ⟨l, σ, C.done I.old I.df I.past (fun x hx hx0 ↦ (C.bufs.fresh x hx hx0).1) C.lines I.same
          I.done⟩))
  · exact (pub4_step hp hpC h hd hSd480 hSd hbud hT C h1).bind fun s2 ⟨g2, h2⟩ ↦ fin h2

end

end

#guard_axioms d4_run

end ProverAsm.Layout.X64.Build.Back
