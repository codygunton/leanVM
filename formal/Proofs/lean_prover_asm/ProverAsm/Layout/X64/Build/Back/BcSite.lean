module

public import ProverAsm.Layout.X64.Build.Disp.SitesOn
public import ProverAsm.Layout.X64.Build.Back.BcInline
public import ProverAsm.Layout.X64.Build.Back.JobBytes
public import ProverAsm.Layout.X64.Build.Jobs.Counters.Local
public import ProverAsm.Layout.X64.Build.Disp.Sites

/-!
# The bytecode counters' dispatch (D5), 2468 to 2581 (x86-64)

- `env5`: the job's environment in the frame; `inv5`: its invariant at the publication's start; `job5`: its `JobAt` for
the site.
- `pub5_step`: the publication, the dispatch and the release, to 2581 with all slots written.
- `d5_run`: **from the memory's fill (2382) to the end's start (2581)**, for every thread count.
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

/-- **The job's environment**, in the frame at `F`: the window at `col`, `g_powers`' buffer at `gb`, the trace at `tr`,
`bytecode_count`'s buffer at `p`. -/
def env5 (F col gb tr p : BitVec 64) : CountersEnv where
  data := F + BitVec.ofNat 64 816
  e := F + BitVec.ofNat 64 240
  e0 := F + BitVec.ofNat 64 1704
  v := F + BitVec.ofNat 64 1344
  f := F + BitVec.ofNat 64 848
  g := F + BitVec.ofNat 64 2176
  h := F + BitVec.ofNat 64 2184
  k := F + BitVec.ofNat 64 296
  gp := F + BitVec.ofNat 64 1264
  gb := gb
  tr := tr
  bb := p
  base := col

/-- The job's objects in the frame. -/
def frE5 : List (Nat × Nat) := [(816, 8), (240, 16), (1704, 8), (848, 16), (2176, 8), (2184, 8), (296, 16), (1344, 24),
    (1264, 24)]

end

public section

/-- What the trampoline reads: objects of the frame, `g_powers`' buffer, `bytecode_count`'s `Vec` and buffer. -/
theorem reads5 {F col gb tr p q : BitVec 64} {gpow : Array K} {bc : Array Nat}
    (hq : InRegions (countersReads (env5 F col gb tr p) gpow bc) q) :
    (∃ x ∈ frE5, InRange (F + BitVec.ofNat 64 x.1) x.2 q) ∨ InRange gb (8 * gpow.size) q ∨ InRange (off tr 192) 24 q ∨
    InRange p (4 * bc.size) q := by
  obtain ⟨r, hr, hq⟩ := hq
  simp only [countersReads, env5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨(816, 8), by decide, hq⟩
  · exact .inl ⟨(240, 16), by decide, hq⟩
  · exact .inl ⟨(1704, 8), by decide, hq⟩
  · exact .inl ⟨(848, 16), by decide, hq⟩
  · exact .inl ⟨(2176, 8), by decide, hq⟩
  · exact .inl ⟨(2184, 8), by decide, hq⟩
  · exact .inl ⟨(296, 16), by decide, hq⟩
  · exact .inl ⟨(1344, 24), by decide, hq⟩
  · exact .inl ⟨(1264, 24), by decide, hq⟩
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sd : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd kc κ : Nat}
  {m0 dS : MachineData} {g0 g : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat} {σ : RtState}
      {ba : BufAddrs} {w : Nat}
  {st : MachineState} {q p : BitVec 64}

/-- The bytes that the job reads: they are ones that a job may use, off the site's own writes and off the window. -/
theorem byte5 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (I : I5 rt S σ0 T pool wp cell sc a tb m0 g0
    dS
    wins b l σ ba 0 g st.data)
    (hp0 : UsizeAt m0.dmem (off (off (proveBuildLoc.exec m0) 56) 200) p.toNat)
    (hq : InRegions (countersReads (env5 (rspOf m0) (colOf ba wins 4) (g 22) (off (proveBuildLoc.exec m0) 56) p)
    (gPowers a.run.span) a.bytecodeCount)
      q) :
    JobByte S σ0 T pool wp cell sc m0 l σ st.data q ∧ ¬ FrW site5 (rspOf m0) q ∧ ¬ InRange (colOf ba wins 4)
        (8 * lenOf wins 4) q := by
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e : ∀ {x}, x < 2888 → (rspOf m0 + BitVec.ofNat 64 x).toNat = (rspOf m0).toNat + x := fun hx ↦
      toNat_add_ofNat _ _ (by omega)
  have offF : ∀ {q}, ¬ InRange (rspOf m0) 2888 q → ¬ FrW site5 (rspOf m0) q := fun hn hx ↦ hn (frW_frame site5_ok hx)
  have f1 : ∀ b ∈ freed1 a, b ∈ a.taken := I.past.sub
  have argc : ∀ {q}, ¬ (σ0.own q ∨ Unm m0 q) → ¬ InRange (colOf ba wins 4) (8 * lenOf wins 4) q := fun hn hx ↦ by
    obtain ⟨-, -, -, -, -, ho⟩ := C.colByte hx
    exact hn ho
  rcases reads5 hq with ⟨x, hx, hq⟩ | hq | hq | hq
  · -- the frame
    have hx2 : x.1 + x.2 ≤ 2888 ∧ 116 ≤ x.1 ∧ 0 < x.2 := by
      have : ∀ x ∈ frE5, x.1 + x.2 ≤ 2888 ∧ 116 ≤ x.1 ∧ 0 < x.2 := by decide
      exact this x hx
    have hr := (Sym.inRange_iff (by rw [e (by omega)]; omega)).1 hq
    rw [e (by omega)] at hr
    have hf : InRange (rspOf m0) 2888 q := (frame_iff h).2 (by omega)
    refine ⟨JobByte.frame h hS8 I.past hf, fun ⟨s, hs, hin⟩ ↦ ?_, fun hc ↦ ?_⟩
    · obtain rfl := List.mem_singleton.1 hs
      rw [Sym.inRange_iff (by rw [e (by decide)]; omega), e (by decide)] at hin
      omega
    · obtain ⟨-, -, -, -, -, ho⟩ := C.colByte hc
      exact (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) ho)).1
        (h.frame.inFrag_iff.2 (by omega))
  · -- `g_powers`' buffer
    have hB := I.base C
    have hs : InRange (gbOf g0).1 (gbOf g0).2 q := by
      show InRange (g0 22) (8 * (g0 26).toNat) q
      rw [← I.old 22 (by decide), ← I.old 26 (by decide), span_eq h hB.base]
      rwa [show (gPowers a.run.span).size = a.run.span from Array.size_ofFn] at hq
    have hE : gbOf g0 ∈ blocksE g0 ba (memF a (winsB a wins) b) := List.mem_cons_self
    obtain ⟨b1, b2, -⟩ := C.bufs.byte hE hs
    obtain ⟨j1, j2⟩ := JobByte.block h hS8 I.past b1 (C.lines _ List.mem_cons_self) hs b2
    exact ⟨j1, offF j2, C.off (x := gbOf g0) (by simp) hs⟩
  · -- `bytecode_count`'s `Vec`
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    have hin : InRange (proveBuildLoc.exec m0) 296 (off (off (proveBuildLoc.exec m0) 56) 192 + BitVec.ofNat 64 i) := by
      rw [off_off, off, add_ofNat_add]
      exact inR _ (by omega)
    have hm : (m0.dmem.get? (off (off (proveBuildLoc.exec m0) 56) 192 + BitVec.ofNat 64 i)).isSome :=
        BarFix.mapped (execAt_mapped h.args.1) hin
    obtain ⟨j1, j2, j3⟩ := JobByte.arg h hS8 f1 I.past (r := (proveBuildLoc.exec m0, 296)) (List.mem_append_left _
        List.mem_cons_self) hin hm
    exact ⟨j1, offF j2, argc j3⟩
  · -- `bytecode_count`'s buffer
    obtain ⟨p', b1, b2, b3, b4⟩ := bc_words h hS8 f1 I.past
    have hpp : p' = p := by
      obtain ⟨-, -, e1, -⟩ := b2
      have e2 := b1 (v := (200, p.toNat)) hp0 (by show 200 + 8 ≤ 224; decide)
      rw [off_off] at e1
      exact BitVec.eq_of_toNat_eq ((wordOf_usizeAt e1).symm.trans (wordOf_usizeAt e2))
    subst hpp
    have h0 : 0 < a.bytecodeCount.size := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hq
      exact absurd hq (Nat.not_lt_zero _)
    obtain ⟨x, hx, hxb⟩ := b4.1 h0
    have hx0 : x ∈ σ0.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_right _ hx)
    obtain ⟨j1, j2, j3⟩ := JobByte.arg h hS8 f1 I.past (List.mem_append_right _ hx) (hxb _ hq)
        (BarFix.mapped (h.rtPre.2.2.1.2.2 x hx0).1 (hxb _ hq))
    exact ⟨j1, offF j2, argc j3⟩

/-- **The job's invariant** at the publication's start. -/
theorem inv5 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (hA : AtT cd m0 c2468 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0) g st) (G : G5 wins ba w g)
    (hn0 : lenOf wins 4 ≠ 0)
    (hp0 : UsizeAt m0.dmem (off (off (proveBuildLoc.exec m0) 56) 200) p.toNat) :
    CountersInv (env5 (rspOf m0) (colOf ba wins 4) (g 22) (off (proveBuildLoc.exec m0) 56) p) w (lenOf wins 4)
      (gPowers a.run.span) a.bytecodeCount st.data.dmem := by
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e : ∀ {x}, x < 2888 → (rspOf m0 + BitVec.ofNat 64 x).toNat = (rspOf m0).toNat + x := fun hx ↦
      toNat_add_ofNat _ _ (by omega)
  have r0 : (c2468.envAt cd g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl st.data
  have wd : ∀ {c : Nat} {v : Sym} {x : BitVec 64}, (⟨0, c + 8, 8, v⟩ : Write) ∈ c2468.words →
      v.eval (c2468.envAt cd g st.data) = x →
      WordAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 c) 8 x.toNat := fun {c v x} hw hv ↦ by
    have := D1.word_at hA hw r0 hv
    rwa [Fragment.fragBase_add m0 (by omega), Nat.add_sub_cancel] at this
  have pt : ∀ {c : Nat}, (Sym.ptr 0 ((c + 8 : Nat) : Int)).eval (c2468.envAt cd g st.data) = rspOf m0 + BitVec.ofNat 64
      c := fun {c} ↦ by
    show (c2468.envAt cd g st.data).base 0 + BitVec.ofInt 64 ((c + 8 : Nat) : Int) = _
    rw [r0, BitVec.ofInt_natCast, Fragment.fragBase_add m0 (by omega), Nat.add_sub_cancel]
  have I := hA.p
  have hB := I.base C
  have hn := C.small
  have hw64 : w < 2 ^ 64 := by have := G.le; omega
  have hs : (g 26).toNat = a.run.span := span_eq h hB.base
  have h26 : g 26 = BitVec.ofNat 64 a.run.span := by rw [← hs]; exact self64 _
  have h22 : g 22 = g0 22 := I.old 22 (by decide)
  have hgE : gbOf g0 ∈ blocksE g0 ba (memF a (winsB a wins) b) := List.mem_cons_self
  have hspan : a.run.span < 2 ^ 61 := hs ▸ hB.base.2.2.2.2.2.1
  have hgsz : (gPowers a.run.span).size = a.run.span := Array.size_ofFn
  have hbc : 0 < a.bytecodeCount.size := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hn0) (win4_le C.model h.bytecodeWindow)
  have hsp0 : 0 < a.run.span := Nat.lt_of_le_of_lt (Nat.zero_le _) (slot_bound h C (i := 0)
      (Nat.pos_of_ne_zero hn0)).2.1
  have hgpos : 0 < (gbOf g0).2 := by show 0 < 8 * (g0 26).toNat; rw [← I.old 26 (by decide), hs]; omega
  have hgl := (C.bufs.fresh _ hgE hgpos).1
  have hgm := I.past.rt.1.2.1.2.2 _ hgl
  have up : ∀ {c n : Nat}, WordAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 (c + 8)) 8 n → WordAt st.data.dmem
    (rspOf m0 + BitVec.ofNat 64 c + 8#64) 8 n :=
    fun {c n} hw ↦ by
      rw [show rspOf m0 + BitVec.ofNat 64 c + 8#64 = _ from add_ofNat_add _ c 8]; exact hw
  have up16 : ∀ {c n : Nat}, WordAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 (c + 16)) 8 n → WordAt st.data.dmem
    (rspOf m0 + BitVec.ofNat 64 c + 16#64) 8 n :=
    fun {c n} hw ↦ by
      rw [show rspOf m0 + BitVec.ofNat 64 c + 16#64 = _ from add_ofNat_add _ c 16]; exact hw
  have nat : ∀ {x : BitVec 64} {y : BitVec 64} {n : Nat}, WordAt st.data.dmem x 8 y.toNat → y = BitVec.ofNat 64 n →
      n < 2 ^ 64 →
    WordAt st.data.dmem x 8 n :=
    fun hw he hn ↦ by rw [he, mod64 hn] at hw; exact hw
  obtain ⟨p', b1, b2, b3, -, b5⟩ := bc_words h hS8 I.past.sub I.past
  have hpp : p' = p := by
    obtain ⟨-, -, e1, -⟩ := b2
    have e2 := b1 (v := (200, p.toNat)) hp0 (by show 200 + 8 ≤ 224; decide)
    rw [off_off] at e1
    exact BitVec.eq_of_toNat_eq ((wordOf_usizeAt e1).symm.trans (wordOf_usizeAt e2))
  subst hpp
  have hcm := C.col.1 hn0
  have hcq := I.past.rt.1.2.1.2.2
  have hchunk : ChunksAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 1344) (colOf ba wins 4) w (lenOf wins 4) :=
    ⟨wd (c := 1344) (v := .var 274) (by decide +kernel) (G.ptr hn0),
      up (c := 1344) (nat (wd (c := 1352) (v := .var 276) (by decide +kernel) rfl) G.chunk hw64),
      up16 (c := 1344) (nat (wd (c := 1360) (v := .var 275) (by decide +kernel) rfl) G.len (by omega)), by
          unfold NoWrap; rw [e (by decide)]; omega⟩
  have hvec : VecAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 1264) (g 22) (gPowers a.run.span).size := by
    rw [hgsz]
    refine ⟨a.run.span, ProverAsm.Bus.X64.usizeAt_of_wordAt (nat (wd (c := 1264) (v := .var 26) (by decide +kernel) rfl)
        h26 (by omega)) (by omega),
      ProverAsm.Bus.X64.usizeAt_of_wordAt (up (c := 1264) (wd (c := 1272) (v := .var 22) (by decide +kernel) rfl))
          (BitVec.isLt _),
      ProverAsm.Bus.X64.usizeAt_of_wordAt (up16 (c := 1264) (nat (wd (c := 1280) (v := .var 26) (by decide +kernel) rfl)
          h26 (by omega))) (by omega),
      Nat.le_refl _, by omega, ?_, hB.base.2.2.2.2.2.2⟩
    rw [h22]
    exact hgm.2.2.1
  refine ⟨wd (c := 816) (v := .ptr 0 248) (by decide +kernel) (pt (c := 240)), wd (c := 240) (v := .ptr 0 1712) (by
      decide +kernel) (pt (c := 1704)),
    up (c := 240) (wd (c := 248) (v := .ptr 0 1352) (by decide +kernel) (pt (c := 1344))),
    wd (c := 1704) (v := .ptr 0 856) (by decide +kernel) (pt (c := 848)), wd (c := 848) (v := .ptr 0 2184) (by
        decide +kernel) (pt (c := 2176)),
    up (c := 848) (wd (c := 856) (v := .ptr 0 2192) (by decide +kernel) (pt (c := 2184))),
    nat (wd (c := 2184) (v := .var 276) (by decide +kernel) rfl) G.chunk hw64, wd (c := 2176) (v := .ptr 0 304) (by
        decide +kernel) (pt (c := 296)),
    wd (c := 296) (v := .ptr 0 1272) (by decide +kernel) (pt (c := 1264)), up (c := 296) (wd (c := 304) (v := .ptr 1 56)
        (by decide +kernel) ?_),
    hchunk, G.pos, hvec, gpow_ks h hB.toBaseE ?_, b2, b3, fun c hc ↦ ?_, List.pairwise_singleton _ _, ?_, fun r hr ↦ ?_⟩
  · show g 18 + BitVec.ofInt 64 56 = _
    rw [hB.base.2.1]
    rfl
  · show NoWrap (g 22) (8 * (g 26).toNat)
    rw [h22, I.old 26 (by decide)]
    exact hgm.2.1
  · obtain rfl := List.mem_singleton.1 hc
    refine ⟨fun i hi ↦ ?_, hcm.2.2.1⟩
    obtain ⟨x, -, -, x1, x2, -⟩ := C.colByte (inR (colOf ba wins 4) hi)
    exact BarFix.mapped (hcq _ x1).1 x2
  · intro q ⟨r, hr, hq⟩ hx
    obtain rfl := List.mem_singleton.1 hr
    exact (byte5 h hS8 C I hp0 hx).2.2 hq
  · simp only [countersReads, env5, List.mem_cons, List.not_mem_nil, or_false] at hr
    have fr : ∀ {c n : Nat}, c + n ≤ 2888 → NoWrap (rspOf m0 + BitVec.ofNat 64 c) n := fun {c n} hc ↦ by
      by_cases h0 : c < 2888
      · unfold NoWrap; rw [e h0]; omega
      · unfold NoWrap; have := (rspOf m0 + BitVec.ofNat 64 c).isLt; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 9 exact fr (Nat.le_of_ble_eq_true rfl)
    · show NoWrap (g 22) (8 * (gPowers a.run.span).size)
      rw [hgsz, h22, ← hs, I.old 26 (by decide)]
      exact hgm.2.1
    · have hx : NoWrap (proveBuildLoc.exec m0) 296 :=
        (h.read (r := (proveBuildLoc.exec m0, 296)) (List.mem_append_left _ List.mem_cons_self)).1.1
      show NoWrap (off (off (proveBuildLoc.exec m0) 56) 192) 24
      unfold NoWrap at hx ⊢
      rw [off_off, off, toNat_add_ofNat _ _ (by omega)]
      omega
    · exact b5

omit [Host] in
/-- A slot of the window is in it. -/
theorem word_sub {c : BitVec 64} {n w : Nat} {t : Claim} (hq : wordsW [c] w n t q) : InRange c (8 * n) q := by
  obtain ⟨j, h1, h2, h3⟩ := hq
  obtain rfl : j = 0 := Nat.lt_one_iff.1 h1
  have h3 : (q - c).toNat < 8 * min (t.stop * w) n := h3
  show (q - c).toNat < _
  omega

/-- **The job at D5's site.** -/
theorem job5 (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc) (h : BuildPreAt .none rt₀ S σ0 T
    pool wp
    cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hd : DrainSpecMachine rt Sd cell sc.off) (hSd : 48 ≤ Sd)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (hA : AtT cd m0 c2468 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0) g st) (G : G5 wins ba w g)
    (hn0 : lenOf wins 4 ≠ 0)
    (hN : g 277 = BitVec.ofNat 64 (nTsk (lenOf wins 4) w)) (hp0 : UsizeAt m0.dmem (off (off (proveBuildLoc.exec m0) 56)
    200) p.toNat) :
    Disp.JobAt site5 rt S σ0 T pool wp cell sc m0 l (freed1 a) σ Sd
      (countersJob (rspOf m0 + BitVec.ofNat 64 816) (addrOf bytecodeCountersVtableLabel) w (lenOf wins 4))
      (CountersJ (env5 (rspOf m0) (colOf ba wins 4) (g 22) (off (proveBuildLoc.exec m0) 56) p) (lenOf wins 4)
          (gPowers a.run.span) a.bytecodeCount)
      (fun _ ↦ InRegions (countersReads (env5 (rspOf m0) (colOf ba wins 4) (g 22) (off (proveBuildLoc.exec m0) 56) p)
        (gPowers a.run.span) a.bytecodeCount))
      (wordsW [colOf ba wins 4] w (lenOf wins 4)) (wordsEff [colOf ba wins 4] w (lenOf wins 4)
          (Counters.cval (gPowers a.run.span) a.bytecodeCount))
      (InRange (colOf ba wins 4) (8 * lenOf wins 4)) (fun _ ↦ False) st.data := by
  have hinv := inv5 h hS8 C hA G hn0 hp0
  have I := hA.p
  have hn := C.small
  have hN1 : nTsk (lenOf wins 4) w ≤ lenOf wins 4 + w - 1 := Nat.div_le_self _ _
  have hwl := G.le
  have hrbx : (reg st.data .rbx).toNat = nTsk (lenOf wins 4) w := by
    rw [show reg st.data .rbx = g 277 from hA.m.regs .rbx (.var 277) rfl, hN, mod64 (by omega)]
  have colJ : ∀ {q}, InRange (colOf ba wins 4) (8 * lenOf wins 4) q → CountersJ (env5 (rspOf m0) (colOf ba wins 4)
      (g 22)
    (off (proveBuildLoc.exec m0) 56) p)
      (lenOf wins 4) (gPowers a.run.span) a.bytecodeCount q := fun hq ↦ ⟨_, List.mem_cons_self, hq⟩
  have hby : ∀ q, CountersJ (env5 (rspOf m0) (colOf ba wins 4) (g 22) (off (proveBuildLoc.exec m0) 56) p) (lenOf wins 4)
    (gPowers a.run.span) a.bytecodeCount q →
      JobByte S σ0 T pool wp cell sc m0 l σ st.data q ∧ ¬ FrW site5 (rspOf m0) q := fun q ⟨r, hr, hin⟩ ↦ by
    rcases List.mem_cons.1 hr with rfl | hr
    · obtain ⟨x, -, xE, x1, x2, x3⟩ := C.colByte hin
      obtain ⟨j1, j2⟩ := JobByte.block h hS8 I.past x1 (C.lines x (C.blocks ▸ xE)) x2 x3
      exact ⟨j1, fun hx ↦ j2 (frW_frame site5_ok hx)⟩
    · have := byte5 h hS8 C I hp0 ⟨r, hr, hin⟩
      exact ⟨this.1, this.2.1⟩
  have hinvm : ∀ {m : MachineData}, (∀ q, CountersJ (env5 (rspOf m0) (colOf ba wins 4) (g 22)
      (off (proveBuildLoc.exec m0) 56) p) (lenOf wins 4)
      (gPowers a.run.span) a.bytecodeCount q → m.dmem.get? q = st.data.dmem.get? q) →
      CountersInv (env5 (rspOf m0) (colOf ba wins 4) (g 22) (off (proveBuildLoc.exec m0) 56) p) w (lenOf wins 4)
        (gPowers a.run.span) a.bytecodeCount m.dmem :=
    fun hag ↦ Counters.countersInv_of_mapped hinv (fun q hq ↦ hag q (Counters.countersJ_of_reads hq)) fun q hq ↦
      by rw [hag q hq]; exact (hby q hq).1.mapped
  have hB : Counters.CountersBound (lenOf wins 4) (gPowers a.run.span) a.bytecodeCount :=
    Counters.countersBound_of_run (r := a.run) (win4_le C.model h.bytecodeWindow) h.bytecodeCounts
  exact
    { data := rfl
      vtable := rfl
      tasks := hrbx.symm
      small := by
        show nTsk (lenOf wins 4) w < _
        omega
      byte := hby
      reads := fun c q _ hq ↦ .inl (Counters.countersJ_of_reads hq)
      writes := fun c q _ hq ↦ ⟨colJ (word_sub hq), word_sub hq⟩
      wr := fun q hq ↦ .inl (C.loose hq)
      run := fun hDA hag _ hJ ↦ Counters.counters_dispatch hpC hd hSd (y := env5 (rspOf m0) (colOf ba wins 4) (g 22)
        (off (proveBuildLoc.exec m0) 56) p) hB hDA (hinvm hag) hJ
      loc := fun hend hag q h1 h2 ↦ (Counters.counters_end (hinvm hag) hend).2 q h1 h2 }

/-- **The publication, the dispatch and the release**, to 2581 with all slots written. -/
theorem pub5_step (hp : PlacedBut 2656 code cd) (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hSd48 : 48 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0
    κ
    g0 dS wins b l σ ba)
    (H : Pub5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba w st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g, AtT cd m0 c2581J (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (bcF a)
        (freed1 a)) g st') st := by
  obtain ⟨hT, hN2, g, hA, G, hN⟩ := H
  have hS8 : 8 ≤ S := by omega
  have I := hA.p
  have hn0 : lenOf wins 4 ≠ 0 := fun h0 ↦ by
    have := nTsk_lt G.pos (n := lenOf wins 4) (t := 0) (by omega)
    omega
  obtain ⟨p, hp0⟩ := bc_ptr h
  have hJ := job5 hpC h hS8 hd hSd48 C hA G hn0 hN hp0
  have hinv := inv5 h hS8 C hA G hn0 hp0
  have hrsp := D2.rsp_cut hA rfl rfl
  have f1 : ∀ b ∈ freed1 a, b ∈ a.taken := C.past.sub
  refine (site_runB site5_ok site5_on hp h hT (tr := countersTrampoline) (by decide +kernel) I.past hA.pc hrsp I.df hSd hbud
    ProverX64V3Clmul.Trace.Append.Body.stopsOk_false rfl hJ).mono fun e he ↦ ?_
  rcases he with hx | ⟨σ1, l1, E⟩
  · exact hx.elim
  have colO : ∀ {q}, InRange (colOf ba wins 4) (8 * lenOf wins 4) q → LooseF σ0 T sc (freed1 a) m0 q := fun hq ↦
      C.loose hq
  have hl1 := E.lines fun i hi q hq hw ↦ (word_firm h hi (.inl hq)).2 (loose_mono f1 (colO hw))
  -- a byte of a block of the build
  have hbB : ∀ {x}, x ∈ blocksE g0 ba (memF a (winsB a wins) b) → ∀ {q}, InRange x.1 x.2 q → JobByte S σ0 T pool wp cell
      sc m0 l σ st.data q ∧
      ¬ FrW site5 (rspOf m0) q := fun {x} hx {q} hq ↦ by
    obtain ⟨b1, b2, -⟩ := C.bufs.byte hx hq
    obtain ⟨j1, j2⟩ := JobByte.block h hS8 I.past b1 (C.lines x (C.blocks ▸ hx)) hq b2
    exact ⟨j1, fun hx ↦ j2 (frW_frame site5_ok hx)⟩
  have hw : ∀ i < lenOf wins 4, WordAt e.data.dmem (colOf ba wins 4 + BitVec.ofNat 64 (8 * i)) 8 (valB a i).toNat :=
      fun i hi ↦ by
    obtain ⟨m, m', hend, hag, hho, hst⟩ := E.ends
    have hin : ∀ j < 8, CountersJ (env5 (rspOf m0) (colOf ba wins 4) (g 22) (off (proveBuildLoc.exec m0) 56) p)
        (lenOf wins 4) (gPowers a.run.span)
        a.bytecodeCount (colOf ba wins 4 + BitVec.ofNat 64 (8 * i + j)) := fun j hj ↦
            ⟨_, List.mem_cons_self, inR _ (by omega)⟩
    have hm := Counters.countersInv_of_mapped hinv (fun q hq ↦ hag q (Counters.countersJ_of_reads hq)) fun q hq ↦ by
      rw [hag q hq]; exact (hJ.byte q hq).1.mapped
    refine ((Counters.counters_end hm hend).1 i hi fun j hj ↦ hho _ (hin j hj)).of_agree fun j hj ↦ ?_
    rw [add_ofNat_add]
    exact hst _ (hin j hj)
  have hPB : BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (bcF a) (freed1 a) g e.data := by
    refine C.done I.old E.df E.past (fun x hx hx0 ↦ ?_) (fun x hx i hi ↦ by rw [hl1 i hi]; exact C.lines x hx i hi)
      (fun x hx q hq hn ↦ (E.same q (hbB hx hq).1 hn (hbB hx hq).2).trans (I.same x hx q hq hn)) hw
    exact E.live x (C.bufs.fresh x (C.blocks ▸ hx) hx0).1 (C.lines x hx)
  refine ⟨g, site_cut h hS8 (B := c2581J) (hA.words (ws := c2581J.words) (by decide +kernel)) I.past E hJ.wr
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl (by decide) (by decide) (by decide +kernel) (fun p hp ↦ ?_) (fun r c n hc i hi ↦ ?_) hPB⟩
  · have r0 : (c2468.envAt cd g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl st.data
    simp only [c2581J, cutK, laterC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine E.rsp.trans (hrsp.symm.trans ?_)
      exact hA.m.regs .rsp (.ptr 0 8) rfl
    · refine (E.regs (.rbp, .rel 224) (by simp [site5])).trans ?_
      have hw := D1.word_at hA (r := 0) (o := 232) (v := .var Reg64.r12.idx) (by decide +kernel) r0 rfl
      rw [Fragment.fragBase_add m0 (by decide)] at hw
      exact (congrArg (BitVec.ofNat 64) hw.2).trans (self64 _).symm
    · refine (E.regs (.r12, .wait 0) (by simp [site5])).trans ?_
      have hw := D1.word_at hA (r := 0) (o := 80) (v := .ptr rD 0) (by decide +kernel) r0 rfl
      rw [Fragment.fragBase_add m0 (by decide)] at hw
      exact (congrArg (BitVec.ofNat 64) hw.2).trans (self64 _).symm
  · rcases reg_cls hA rfl rfl (I.base C) hc hi with hx | ⟨x, hx, hin⟩
    · exact .inl ⟨hx, fun ⟨y, hy, hin⟩ ↦ keep_loose h hS8 hx (.inr ⟨y, f1 y hy, hin⟩), id⟩
    · have hk : keptB g = keptB g0 := by
        unfold keptB gbOf
        rw [I.old 22 (by decide), I.old 26 (by decide), I.old 98 (by decide), I.old 99 (by decide), I.old 173 (by
            decide)]
      rw [hk] at hx
      exact .inr ⟨(hbB (List.mem_append_left (ba.blocks (memF a (winsB a wins) b)) hx) hin).1, C.off hx hin⟩

/-- **From the memory's fill (2382) to the end's start (2581)**, for every thread count. -/
theorem d5_run (hp : PlacedBut 2656 code cd) (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hSd48 : 48 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtT cd m0 c2382 P g st) (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g st.data wins b l σ ba) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g, AtT cd m0 c2581J (BackF Q rt S σ0 T pool wp cell sc a cd tb
        m0 (bcF a) (freed1 a)) g st')
      st := by
  have hS8 : 8 ≤ S := by omega
  refine (s5_run hp h hS8 hA C).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨w, h1⟩ | ⟨g1, h1⟩
  · exact pub5_step hp hpC h hd hSd48 hSd hbud C h1
  · have I := h1.p
    exact .done _ ⟨g1, h1.imp (C.done I.old I.df I.past (fun x hx hx0 ↦ (C.bufs.fresh x (C.blocks ▸ hx) hx0).1)
        C.lines I.same I.done)⟩

end

end

#guard_axioms d5_run

end ProverAsm.Layout.X64.Build.Back
