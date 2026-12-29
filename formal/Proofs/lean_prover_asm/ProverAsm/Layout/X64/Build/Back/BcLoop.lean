module

public import ProverAsm.Layout.X64.Build.Back.BcRun
public import ProverAsm.Layout.X64.Build.Back.FreshExt

/-!
# The bytecode counters (D5) (x86-64): a slot's facts across a walk

`S5`: the facts at a slot of the inline loop. `S5.keep`, `walk5`: across a walk that writes the frame.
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
  have n24 : NoWrap (g' 288) 4 := noWrap_in hxm.2.1 (Nat.le_of_lt hxm.2.2.2.1) (by decide) (by decide) b24
  have n25 : NoWrap (g' 289) 8 := noWrap_in hgm.2.1 (Nat.le_of_lt hgm.2.2.2.1) (by decide) (by decide) b25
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

end

end

end ProverAsm.Layout.X64.Build.Back
