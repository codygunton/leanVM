module

public import ProverAsm.Layout.X64.Build.Back.MemRun

/-!
# The memory's columns (D4) (x86-64): the facts of the three ways

`Page4`, `Small4`, `Blocks4`: what holds at a small memory's page, at its loop, and at the fill by blocks.
`page_edge`:
the edge to a page.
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

section
variable [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64)
  (m0 : MachineData) (g0 : Nat → BitVec 64) (dS : MachineData) (wins : Array Win) (b : Bufs) (l : Nat → BitVec 64 × Nat)
      (σ : RtState) (ba : BufAddrs)

/-- **A small memory with a page** (2164). -/
def Page4 (st : MachineState) : Prop := a.mem.len < 1024 ∧ a.mem.pages.size ≠ 0 ∧ ∃ g, AtT cd m0 c2164
    (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0) g st ∧ G4 wins ba g

/-- **A small memory**, its first page in RAX (2341). -/
def Small4 (st : MachineState) : Prop := a.mem.len < 1024 ∧ ∃ g, AtT cd m0 c2341 (I4 rt S σ0 T pool wp cell sc a tb m0
    g0 dS wins b l σ ba 0) g st ∧
    G4 wins ba g ∧ g 264 = page0 a

/-- **The fill by blocks**: at the inline call's set-up (2331), or at the publication (2191). -/
def Blocks4 (B : Cut2) (st : MachineState) : Prop :=
  1024 ≤ a.mem.len ∧ ∃ g, AtT cd m0 B (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0) g st ∧ G4 wins ba g ∧
      g 276 = BitVec.ofNat 64
    (a.mem.len / 1024)

end

end

public section

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sd Sr Sm : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
    {cd kc κ : Nat}
  {m0 dS d : MachineData} {g0 g g' : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat}
      {σ : RtState} {ba : BufAddrs}
  {A : Cut2} {st st1 : MachineState} {q : BitVec 64}

/-- The windows' words: their lengths, and the addresses of the ones with a slot. -/
theorem win_words {F : Array Win → Bufs → Bufs} {n : Nat} (hM : ModelAt a n wins b) (hb : BufMem σ0 m0 a g ba
    (F (winsB a wins) b) (winsB a wins) σ d)
    {c : Nat} (hc : c < 5) :
    WordAt d.dmem (g 173 + BitVec.ofNat 64 (16 * c + 8)) 8 (lenOf wins c) ∧
      (lenOf wins c ≠ 0 → WordAt d.dmem (g 173 + BitVec.ofNat 64 (16 * c)) 8 (colOf ba wins c).toNat) := by
  have hw := hb.wins
  have h4 : c < (winsB a wins).size := by rw [hw.1]; exact Nat.lt_trans hc (by decide)
  have e : (winsB a wins)[c] = wins.getD c Win.empty := by
    rw [← (win_col hM hc).1, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h4]
    rfl
  have := hw.2 c h4
  rw [e, (win_col hM hc).2.1] at this
  exact ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt this.1, fun h0 ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt (this.2 h0)⟩

/-- **The edge to a small memory's page**: the first page's address becomes a region. -/
theorem page_edge (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (hsz : a.mem.pages.size ≠ 0) {lf : Leaf}
    (hA : AtT cd m0 c2126 (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0) g st) (h77 : g 277 = a.pagesBuf)
    (hs : lf.stop = .at 2164)
    (hok : edgeT c2126 limF { e := { B := c2164 }, na := [(.load 1 8 8, 24, 0)] } lf.S = true) (hw : writesWithin lf.S
    limF = true)
    (hpB : pB (σB { B := c2164 } lf.S) [] c2126 c2164 = 24) (ho : ∀ q ∈ σB { B := c2164 } lf.S, 264 ≤ q.1)
      (hsg : sameG (σB { B := c2164 } lf.S) 277 = true)
    (hl : lf.Holds (c2126.envAt cd g st.data) cd st1) :
    AtT cd m0 c2164 (I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0) (gOf (σB { B := c2164 } lf.S)
        (c2126.envAt cd g st.data)) st1 := by
  have k : ∀ j < 264, gOf (σB { B := c2164 } lf.S) (c2126.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low ho _ hj
  have I' := walk4 h hS8 C hA rfl rfl (Nat.zero_le _) hw hl k
  have v77 : gOf (σB { B := c2164 } lf.S) (c2126.envAt cd g st.data) 277 = a.pagesBuf := (gOf_same hsg).trans h77
  have hB := I'.base C
  obtain ⟨⟨-, -, ⟨cap, -, v1, -⟩, hnb, -⟩, -⟩ := cells_at h hS8 I'.past
  obtain ⟨hmt, -, hpc⟩ := hl
  rw [hs] at hpc
  generalize hg' : gOf (σB { B := c2164 } lf.S) (c2126.envAt cd g st.data) = g' at *
  have hfr : Fresh2 m0 st1.data (fun _ ↦ True) c2164 g' 24 := by
    have r24 : (c2164.regions g')[24]? = some (g' 277, 8) := rfl
    have hr3 : ∀ {r c n}, 24 ≤ r → (c2164.regions g')[r]? = some (c, n) → r = 24 := fun {r c n} hr hrb ↦ by
      rw [Cut.regions_get] at hrb
      rcases Nat.lt_or_ge r 25 with h | h
      · omega
      · rw [List.getElem?_eq_none (show c2164.rs.length ≤ r from h)] at hrb
        cases hrb
    refine fresh_ext h hS8 C.bufs I'.past.rt.1.2.1 (frag17 hA rfl (k 17 (by decide))) hB.base.2.2.2.1 I'.old (Wn :=
        fun _ ↦ False) (fun h ↦ h.elim)
      (by decide +kernel) (fun hr hlt k' hk ↦ ext_cls hA (hA.p.base C) rfl rfl (by decide +kernel) hA.p.old k hr hlt hk)
          (fun r c n hr hrb ↦ ?_)
      fun r r2 c n c2 n2 h1 h2 hne _ _ hr hr2 ↦ absurd ((hr3 h1 hr).trans (hr3 h2 hr2).symm) hne
    obtain rfl := hr3 hr hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r24.symm.trans hrb))
    rw [v77]
    refine ⟨by unfold NoWrap at hnb ⊢; omega, .inl ⟨by decide +kernel, .inl fun k hk ↦ ?_⟩⟩
    have K := (cell_src h hS8 I'.past (q := a.pagesBuf + BitVec.ofNat 64 k) ⟨(a.pagesBuf, 8 * a.mem.pages.size),
      by simp [cellReads], inR _ (by omega)⟩).1
    exact ⟨K.job.mapped, K.own, K.frame, K.stack, K.task⟩
  subst hg'
  refine hA.edge (t := { e := { B := c2164 }, na := [(.load 1 8 8, 24, 0)] }) hmt hpc hok (by rw [hpB]; exact hfr)
      (fun q hq ↦ ?_)
    (fun _ hq ↦ absurd hq List.not_mem_nil)
    fun _ _ _ ↦ I'
  obtain rfl := List.mem_singleton.1 hq
  refine Eq.trans ?_ (BitVec.add_zero _).symm
  refine Eq.trans ?_ v77.symm
  refine (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (v := a.pagesBuf.toNat) ?_).trans (self64 _).symm
  show WordAt st1.data.dmem (gOf (σB { B := c2164 } lf.S) (c2126.envAt cd g st.data) 18 + BitVec.ofNat 64 8) 8 _
  rw [hB.base.2.1]
  exact ProverAsm.Bus.X64.wordAt_of_usizeAt v1

end

end

end ProverAsm.Layout.X64.Build.Back
