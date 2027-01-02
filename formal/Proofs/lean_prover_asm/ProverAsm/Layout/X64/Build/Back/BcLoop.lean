module

public import ProverAsm.Layout.X64.Build.Back.BcRun
public import ProverAsm.Layout.X64.Build.Back.FreshExt

/-!
# The bytecode counters (D5) (x86-64): a slot's regions

- `open5`: an edge to the slot loop's head: the slot's count, its power and the slot itself become regions.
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

/-- The slots of task `t`'s chunk. -/
def cLen (n w t : Nat) : Nat := min w (n - w * t)

/-- **The ghosts of a task's slot loop.** -/
structure S5 (a : BuildArgs) (wins : Array Win) (ba : BufAddrs) (w t : Nat) (g : Nat → BitVec 64) : Prop where
  win : G5 wins ba w g
  tasks : g 277 = BitVec.ofNat 64 (nTsk (lenOf wins 4) w)
  lt : t < nTsk (lenOf wins 4) w
  task : g 280 = BitVec.ofNat 64 t
  neg : g 281 = -BitVec.ofNat 64 t
  off8 : g 282 = BitVec.ofNat 64 (8 * t)
  addr : g 283 = colOf ba wins 4 + BitVec.ofNat 64 (8 * (w * t))
  bytes : g 284 = BitVec.ofNat 64 (8 * cLen (lenOf wins 4) w t)
  count : g 287 = BitVec.ofNat 64 a.bytecodeCount.size

end

public section

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb
    : BitVec
    64} {sc : Scratches}
    {a : BuildArgs} {cd κ : Nat}
  {m0 dS : MachineData} {g0 g g' : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat}
      {σ : RtState} {ba : BufAddrs}
    {m w t i j : Nat}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {st st' : MachineState} {lf : Leaf}

omit [Host] in
theorem S5.keep (H : S5 a wins ba w t g) (he : ∀ j, 274 ≤ j → j < 285 ∨ j = 287 → g' j = g j) : S5 a wins ba w t g' :=
    by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  exact ⟨h1.keep (he _ (by decide) (by decide)) (he _ (by decide) (by decide)) (he _ (by decide) (by decide)),
    (he _ (by decide) (by decide)).trans h2, h3,
    (he _ (by decide) (by decide)).trans h4, (he _ (by decide) (by decide)).trans h5,
    (he _ (by decide) (by decide)).trans h6,
    (he _ (by decide) (by decide)).trans h7, (he _ (by decide) (by decide)).trans h8,
    (he _ (by decide) (by decide)).trans h9⟩

/-- The build's own writes of a walk within the frame and `IN_TASK`. -/
theorem walk5 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp
    cell sc a cd tb m0 κ g0 dS wins b
    l σ ba)
    (hA : AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g st)
    (h0 : A.rs[0]? = some (17, 2888 + 8))
      (h4 : A.rs[4]? = some (56, 1))
    (hm : m ≤ lenOf wins 4) (hw : writesWithin lf.S limF = true) (hl : lf.Holds (A.envAt cd g st.data) cd st')
    (he : ∀ j < 264, g' j = g j) :
    I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m g' st'.data := by
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := (hA.p.base C).base.2.2.2.1
  exact hA.p.move h hS8 C hm he hl.1.df (hl.1.kept_ro hA.wf) (hl.1.sameOutside_within hA.wf hw) fun q hq ↦
      (inLimF h hA h0 h4 h56 hq).imp_right .inl

/-- The bounds of `bytecode_count` at a slot. -/
theorem slot_bound (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (C : C5 Q rt S σ0 T pool wp
    cell sc a
    cd
    tb m0 κ g0 dS wins b l σ ba)
    (hi : i < lenOf wins 4) : ∃ hb : i < a.bytecodeCount.size, a.bytecodeCount[i] < a.run.span ∧ a.bytecodeCount.getD i
    0 = a.bytecodeCount[i] := by
  have hb := Nat.lt_of_lt_of_le hi (win4_le C.model h.bytecodeWindow)
  exact ⟨hb, Nat.lt_of_lt_of_le (h.bytecodeCounts i hb) (Nat.le_max_right _ _),
    by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb]; rfl⟩

omit [Host] in
/-- A small range within a range below `2^63` does not wrap. -/
theorem noWrap_in {x : BitVec 64 × Nat} {c : BitVec 64} {n : Nat} (hnw : NoWrap x.1 x.2) (hx : x.2 ≤ 2 ^ 63)
    (hn : 0 < n) (hn8 : n ≤ 8)
    (hin : ∀ k < n, InRange x.1 x.2 (c + BitVec.ofNat 64 k)) : NoWrap c n := by
  have h1 := hin 0 hn
  have h2 := hin (n - 1) (by omega)
  rw [Sym.inRange_iff hnw] at h1 h2
  unfold NoWrap at hnw ⊢
  rw [show c + BitVec.ofNat 64 0 = c from BitVec.add_zero c] at h1
  have := c.isLt
  by_cases hc : c.toNat + (n - 1) < 2 ^ 64
  · rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ hc] at h2
    omega
  · have e : (c + BitVec.ofNat 64 (n - 1)).toNat = c.toNat + (n - 1) - 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e] at h2
    omega

/-- **The slot's three regions are fresh**: its count's cell, its power's word, the slot. -/
theorem fresh5 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp
    cell sc a cd tb m0 κ g0 dS wins
    b l σ ba)
    {d' : MachineData} (I' : I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba i g' d')
    (h17 : g' 17 = Fragment.fragBase m0)
    (hcls : ∀ {r b' n}, (c2745.regions g')[r]? = some (b', n) → r < 24 → ∀ k < n,
      InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b' + BitVec.ofNat 64 k) ∨ ∃ z ∈ keptB g0,
          InRange z.1 z.2 (b' + BitVec.ofNat 64 k))
    {x : BitVec 64 × Nat} (hx : x ∈ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56)) (b24 : ∀ k < 4, InRange x.1
    x.2
      (g' 288 + BitVec.ofNat 64 k))
    (b25 : ∀ k < 8, InRange (gbOf g0).1 (gbOf g0).2 (g' 289 + BitVec.ofNat 64 k))
    (b26 : ∀ k < 8, InRange (colOf ba wins 4) (8 * lenOf wins 4) (g' 290 + BitVec.ofNat 64 k)) (hi : i < lenOf wins 4) :
    Fresh2 m0 d' (fun _ ↦ True) c2745 g' 24 := by
  have hxm := h.rtPre.2.2.1.2.2 x (h.2.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_right _ hx))
  have hB := I'.base C
  have hgbE : gbOf g0 ∈ blocksE g0 ba (memF a (winsB a wins) b) := List.mem_cons_self
  have hla := I'.past.rt.1.2.1
  have hgl := (C.bufs.byte hgbE (b25 0 (by decide))).1
  have hgm := hla.2.2 _ hgl
  have hsm := C.small
  have n24 : NoWrap (g' 288) 4 := noWrap_in hxm.2.1 (Nat.le_of_lt (Nat.lt_trans hxm.2.2.2.1 (by decide))) (by decide) (by decide) b24
  have n25 : NoWrap (g' 289) 8 := noWrap_in hgm.2.1 (Nat.le_of_lt (Nat.lt_trans hgm.2.2.2.1 (by decide))) (by decide) (by decide) b25
  have n26 : NoWrap (g' 290) 8 := noWrap_in (x := (colOf ba wins 4, 8 * lenOf wins 4)) (C.col.1 (by omega)).2.2.1
    (by show 8 * lenOf wins 4 ≤ 2 ^ 63; omega)
    (by decide) (by decide) b26
  have r24 : (c2745.regions g')[24]? = some (g' 288, 4) := rfl
  have r25 : (c2745.regions g')[25]? = some (g' 289, 8) := rfl
  have r26 : (c2745.regions g')[26]? = some (g' 290, 8) := rfl
  have hlen : c2745.rs.length = 27 := by decide +kernel
  have hro : 24 ∈ c2745.ro ∧ 25 ∈ c2745.ro ∧ 26 ∉ c2745.ro := by decide +kernel
  have hr3 : ∀ {r c n}, 24 ≤ r → (c2745.regions g')[r]? = some (c, n) → r = 24 ∨ r = 25 ∨ r = 26 := fun {r c n} hr hrb ↦
      by
    rw [Cut.regions_get] at hrb
    rcases Nat.lt_or_ge r 27 with h | h
    · omega
    · rw [List.getElem?_eq_none (show c2745.rs.length ≤ r by rw [hlen]; exact h)] at hrb
      cases hrb
  refine fresh_ext h hS8 C.bufs hla h17 hB.base.2.2.2.1 I'.old (Wn := InRange (colOf ba wins 4) (8 * lenOf wins 4))
    (fun hq ↦ let ⟨x, hx, _, _, hin, _⟩ := C.colByte hq; ⟨x, hx, hin⟩) (by decide +kernel) hcls
      (fun r c n hr hrb ↦ ?_) fun r r2 c n c2 n2 h1 h2 hne ha hb hr hr2 ↦ ?_
  · rcases hr3 hr hrb with rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r24.symm.trans hrb))
      refine ⟨n24, .inl ⟨hro.1, .inl fun k hk ↦ ?_⟩⟩
      have K := src_byte h hS8 I'.past (r := x) (List.mem_append_left _ (List.mem_append_right _ hx)) (b24 k hk)
          (BarFix.mapped hxm.1 (b24 k hk))
        (arg_nfr h C.past.sub (List.mem_append_right _ hx) (b24 k hk))
      exact ⟨K.job.mapped, K.own, K.frame, K.stack, K.task⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r25.symm.trans hrb))
      exact ⟨n25, .inl ⟨hro.2.1, .inr b25⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r26.symm.trans hrb))
      exact ⟨n26, .inr ⟨hro.2.2, b26⟩⟩
  · rcases hr3 h1 hr with rfl | rfl | rfl
    · exact absurd hro.1 ha
    · exact absurd hro.2.1 ha
    · rcases hr3 h2 hr2 with rfl | rfl | rfl
      · exact absurd hro.1 hb
      · exact absurd hro.2.1 hb
      · exact absurd rfl hne

/-- **An edge to the slot loop's head** at slot `i`. -/
theorem open5 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp
    cell sc a cd tb m0 κ g0 dS wins b
    l σ ba)
    (hA : AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba i) g st) (hAr : A.rs = rsE)
    (hAl : A.labels = labs1)
    (hi : i < lenOf wins 4) {p : BitVec 64} (hp0 : UsizeAt m0.dmem (off (off (proveBuildLoc.exec m0) 56) 200) p.toNat)
    (hs : lf.stop = .at 2745) (hok : edgeT A limF { e := { B := c2745 }, na := al5 } lf.S = true)
    (hw : writesWithin lf.S limF = true)
    (hp : pB (σB { B := c2745 } lf.S) [] A c2745 = 24) (ho : ∀ q ∈ σB { B := c2745 } lf.S, 264 ≤ q.1)
    (hl : lf.Holds (A.envAt cd g st.data) cd st')
    (h85 : gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data) 285 = BitVec.ofNat 64 i)
    (h88 : gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data) 288 = p + BitVec.ofNat 64 (4 * i))
    (h89 : gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data) 289 = g0 22 + BitVec.ofNat 64 (8 * a.bytecodeCount.getD i
    0))
    (h90 : gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data) 290 = colOf ba wins 4 + BitVec.ofNat 64 (8 * i))
    (h36 : gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data) 283 + gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data)
    286 =
      colOf ba wins 4 + BitVec.ofNat 64 (8 * i)) :
    AtT cd m0 c2745 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba i) (gOf (σB { B := c2745 } lf.S)
        (A.envAt cd g st.data)) st' := by
  have h0 : A.rs[0]? = some (17, 2888 + 8) := by rw [hAr]; rfl
  have h4 : A.rs[4]? = some (56, 1) := by rw [hAr]; rfl
  have he : ∀ j < 264, gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low ho _ hj
  have I' := walk5 h hS8 C hA h0 h4 (Nat.le_of_lt hi) hw hl he
  generalize hg' : gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data) = g' at *
  obtain ⟨hb, hsp, hgb⟩ := slot_bound h C hi
  rw [hgb] at h89
  have f1 : ∀ b ∈ freed1 a, b ∈ a.taken := C.past.sub
  -- `bytecode_count`
  obtain ⟨p', b1, b2, b3, b4⟩ := bc_words h hS8 f1 I'.past
  have hpp : p' = p := by
    obtain ⟨-, -, e1, -⟩ := b2
    have e2 := b1 (v := (200, p.toNat)) hp0 (by show 200 + 8 ≤ 224; decide)
    rw [off_off] at e1
    exact BitVec.eq_of_toNat_eq ((wordOf_usizeAt e1).symm.trans (wordOf_usizeAt e2))
  subst hpp
  obtain ⟨x, hx, hxb⟩ := b4.1 (by omega)
  have b24 : ∀ k < 4, InRange x.1 x.2 (g' 288 + BitVec.ofNat 64 k) := fun k hk ↦ by
    rw [h88, add_ofNat_add]
    exact hxb _ (inR _ (by omega))
  have hB := I'.base C
  have hspn := span_eq h hB.base
  have hg22 : g' 22 = g0 22 := I'.old 22 (by decide)
  rw [I'.old 26 (by decide)] at hspn
  have b25 : ∀ k < 8, InRange (gbOf g0).1 (gbOf g0).2 (g' 289 + BitVec.ofNat 64 k) := fun k hk ↦ by
    rw [h89, add_ofNat_add]
    exact inR _ (by show _ < 8 * (g0 26).toNat; omega)
  have b26 : ∀ k < 8, InRange (colOf ba wins 4) (8 * lenOf wins 4) (g' 290 + BitVec.ofNat 64 k) := fun k hk ↦ by
    rw [h90, add_ofNat_add]
    exact inR _ (by omega)
  have h17 : g' 17 = Fragment.fragBase m0 := by
    have := Fragment.region0 hA h0 st.data
    change (A.regions g)[0]? = _ at this
    rw [Cut.regions_get, h0] at this
    exact (he 17 (by decide)).trans (congrArg Prod.fst (Option.some.inj this))
  have hfr : Fresh2 m0 st'.data (fun _ ↦ True) c2745 g' 24 := fresh5 h hS8 C I' h17 (fun hr hlt k hk ↦
      ext_cls hA (hA.p.base C) hAr hAl
    (by decide +kernel) hA.p.old he hr hlt hk) hx b24 b25 b26 hi
  obtain ⟨hmt, -, hpc⟩ := hl
  rw [hs] at hpc
  subst hg'
  refine hA.edge (t := { e := { B := c2745 }, na := al5 }) hmt hpc hok (by rw [hp]; exact hfr) (fun q hq ↦ ?_)
      (fun _ hq ↦ absurd hq List.not_mem_nil)
    fun _ _ _ ↦ I'
  have z0 : ∀ y : BitVec 64, y + BitVec.ofInt 64 0 = y := fun y ↦ BitVec.add_zero y
  have h18 := hB.base.2.1
  simp only [al5, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · refine Eq.trans ?_ (z0 _).symm
    refine Eq.trans ?_ h88.symm
    have hld : (Sym.load 1 256 8).eval (c2745.envAt cd (gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data)) st'.data) =
        p' := by
      refine (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (v := p'.toNat) ?_).trans (self64 _).symm
      have e2 := ProverAsm.Bus.X64.wordAt_of_usizeAt (b1 (v := (200, p'.toNat)) hp0 (by show 200 + 8 ≤ 224; decide))
      rw [off_off, off] at e2
      show WordAt st'.data.dmem (gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data) 18 + BitVec.ofNat 64 256) 8 _
      rw [h18]
      exact e2
    show (Sym.load 1 256 8).eval _ + gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data) 285 * BitVec.ofNat 64 4 = _
    rw [hld, h85, ← BitVec.ofNat_mul, Nat.mul_comm]
  · refine Eq.trans ?_ (z0 _).symm
    refine Eq.trans ?_ h89.symm
    have hld : (Sym.load 24 0 4).eval (c2745.envAt cd (gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data)) st'.data) =
        BitVec.ofNat 64
      a.bytecodeCount[i] := by
      refine ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' ?_
      show WordAt st'.data.dmem (gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data) 288 + BitVec.ofNat 64 0) 4 _
      rw [h88, show ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y from fun y ↦ BitVec.add_zero y]
      exact b3 i hb
    show gOf (σB { B := c2745 } lf.S) (A.envAt cd g st.data) 22 + (Sym.load 24 0 4).eval _ * BitVec.ofNat 64 8 = _
    rw [hld, hg22, ← BitVec.ofNat_mul, Nat.mul_comm]
  · exact (h36.trans h90.symm).trans (z0 _).symm

end

end

#guard_axioms open5

end ProverAsm.Layout.X64.Build.Back
