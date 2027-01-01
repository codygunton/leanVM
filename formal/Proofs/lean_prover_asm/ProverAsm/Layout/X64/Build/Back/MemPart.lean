module

public import ProverAsm.Layout.X64.Build.Fences
public import ProverAsm.Layout.X64.Build.Back.MemRun

/-!
# The memory's columns (D4) (x86-64): the set-up

`len_step` (2126 on): the windows are as long as the memory, then to a small memory's page, to its loop, to the inline
fill by blocks or to the
publication. `page_small`, `loop_step`: to the loop's head. `blocks_end` (2336 to 2382): the end of the fill by blocks.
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

/-- **From the tables' fills' end** (2126): the windows are as long as the memory; to a small memory's path or to the
fill by blocks. -/
theorem len_step {Stp : MachineState → Prop} [PanicOk Stp a] (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool
    wp cell
    tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hκ : a.mem.len = 2 ^ κ)
    (hA : AtT cd m0 c2126 (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (fun _ b ↦ b) (freed1 a)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ wins b l σ ba, C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g
        st.data wins b l σ ba ∧
      (Page4 rt S σ0 T pool wp cell sc a cd tb m0 g st.data wins b l σ ba st' ∨ Small4 rt S σ0 T pool wp cell sc a cd tb
          m0 g st.data wins b l σ ba
        st' ∨ Blocks4 rt S σ0 T pool wp cell sc a cd tb m0 g st.data wins b l σ ba c2331 st' ∨ (2 ≤ T ∧
        Blocks4 rt S σ0 T pool wp cell sc a cd tb m0 g st.data wins b l σ ba c2191 st'))) st := by
  obtain ⟨hB, hQ, hrows, wins, b, l, σ, ba, hM, P, hln, hbm⟩ := hA.p
  obtain ⟨h24, hlt⟩ := len_ghost h hB
  obtain ⟨g1, hA1, f1, f2⟩ := sets (I := fun _ _ ↦ True) (fun _ _ _ _ _ ↦ trivial) (fun _ ↦ a.pagesBuf) [277]
      (hA.imp trivial) (by decide +kernel)
  have k : ∀ j ≠ 277, g1 j = g j := fun j hj ↦ f2 j (by simpa using hj)
  have hWd := fun {c : Nat} (hc : c < 5) ↦ win_words (F := fun _ b ↦ b) hM hbm hc
  have b23 : (c2126.envAt cd g1 st.data).base 23 = g 173 := k 173 (by decide)
  have hlen : ∀ c < 4, (lenC c).eval (c2126.envAt cd g1 st.data) = !decide (lenOf wins c = a.mem.len) := fun c hc ↦
    congrArg (!·) (eq_eval (E := c2126.envAt cd g1 st.data) (x := .load 23 (16 * c + 8) 8) (y := .var 24)
      (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by
      show WordAt st.data.dmem ((c2126.envAt cd g1 st.data).base 23 + BitVec.ofNat 64 (16 * c + 8)) 8 _
      rw [b23]
      exact (hWd (by omega)).1)) ((k 24 (by decide)).trans h24)
        (by have := wordOf_lt_pow st.data.dmem (g 173 + BitVec.ofNat 64 (16 * c + 8)) 8;
            rw [(hWd (c := c) (by omega)).1.2] at this; exact this) hlt)
  have hsmall : bigC.eval (c2126.envAt cd g1 st.data) = !decide (a.mem.len < 1024) :=
    congrArg (!·) (ult_eval (E := c2126.envAt cd g1 st.data) (x := .var 24) (y := .lit 1024) ((k 24 (by decide)).trans
        h24) (n := 1024) rfl hlt
      (by decide))
  obtain ⟨hcs, hun⟩ := cells_at h hS8 P
  have b1 : (c2126.envAt cd g1 st.data).base 1 = proveBuildLoc.exec m0 := (k 18 (by decide)).trans hB.base.2.1
  have hpg : noPage.eval (c2126.envAt cd g1 st.data) = decide (a.mem.pages.size = 0) := by
    obtain ⟨-, -, ⟨cap, -, -, v2, -⟩, -⟩ := hcs
    exact eq_eval (E := c2126.envAt cd g1 st.data) (x := .load 1 16 8) (y := .lit 0)
        (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (by
      show WordAt st.data.dmem ((c2126.envAt cd g1 st.data).base 1 + BitVec.ofNat 64 16) 8 _
      rw [b1]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt v2)) (n := 0) rfl v2.1 (by decide)
  have hshr : (Sym.bin .shr .W64 (.var 24) (.lit 10)).eval (c2126.envAt cd g1 st.data) = BitVec.ofNat 64
      (a.mem.len / 1024) := by
    show BinOp.apply .shr .W64 (g1 24) (BitVec.ofNat 64 10) = _
    rw [k 24 (by decide), h24]
    exact shr10 hlt
  refine AtT.walkB hp hA1 m0_ok hA1.pc hA1.m fun lf hc hlf st' hl ↦ ?_
  have co := fun {c : SBool} {v : Bool} (hq : lf.conds.contains (c, v) = true) ↦
      mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hq)
  rw [chkM0, Bool.or_eq_true] at hc
  rcases hc with hc | hx
  · -- a window that is not as long as the memory: the `assert_eq!`
    obtain ⟨hst, hc⟩ := Bool.and_eq_true_iff.1 hc
    obtain ⟨c, hcm, hc⟩ := List.any_eq_true.1 hc
    have hc4 := List.mem_range.1 hcm
    have h1 := co hc
    rw [hlen c hc4] at h1
    unfold isStop at hst
    rcases hlf with ⟨i, hs, hi, -, hr⟩ | ⟨t, hs, ht, -⟩ | ⟨t, l', hs, -⟩
    · have hpc := hl.2.2
      rw [hs] at hpc
      refine (panic_leafB (a := a) hp hA1 rfl hl.1 hr hi hpc fun hf ↦ ?_).mono fun _ hx ↦ .inl hx
      obtain ⟨p, hpl, hv⟩ := hf.memory c hc4
      obtain ⟨b0, bP, hsp, -⟩ := hM.ex
      rw [decide_eq_true (show lenOf wins c = a.mem.len from (split_len hsp hpl).trans hv)] at h1
      cases h1
    · rw [hs] at hst
      have hst : stopSites.contains t.e.B.i = true := hst
      rw [tgt4_plain ht] at hst
      cases hst
    · rcases hs with hs | hs <;> rw [hs] at hst <;> cases hst
  have hed := leaf4 hlf
  rw [Bool.and_eq_true, Bool.and_eq_true] at hx
  obtain ⟨⟨c0, hw⟩, hx⟩ := hx
  have C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g st.data wins b l σ ba := ⟨hκ, hB, hQ, hrows, hM, fun c hc ↦ by
    have := co (List.all_eq_true.1 c0 c (List.mem_range.2 hc))
    rw [hlen c hc] at this
    simpa using this, P, hln, hbm⟩
  have hA2 := hA1.imp (C.start.ghost (g' := g1) fun j hj ↦ k j (by omega))
  have cols : ∀ {B : Cut2}, colsG (σB { B := B } lf.S) = true →
      G4 wins ba (gOf (σB { B := B } lf.S) (c2126.envAt cd g1 st.data)) :=
    fun {B} hg c hc ↦ (gOf_some (List.all_eq_true.1 hg c (List.mem_range.2 hc))).trans
        ((ProverX64V3Clmul.Mle.EqEval.load_of_wordAt'
      (v := (colOf ba wins c).toNat) (by
      show WordAt st.data.dmem ((c2126.envAt cd g1 st.data).base 23 + BitVec.ofNat 64 (16 * c)) 8 _
      rw [b23]
      exact (hWd (by omega)).2 (by have := C.pos; rw [C.lens c hc]; omega))).trans (self64 _).symm)
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hx
  refine .done _ (.inr ⟨wins, b, l, σ, ba, C, ?_⟩)
  rcases hx with (⟨⟨⟨⟨⟨⟨hs, c1⟩, c2⟩, hpB⟩, ho⟩, c3⟩, c4⟩ | ⟨⟨⟨⟨⟨⟨hs, c1⟩, c2⟩, hpB⟩, ho⟩, c3⟩, c4⟩) |
    ⟨⟨ho, c1⟩, ⟨⟨hs, c3⟩, c4⟩ | ⟨⟨⟨⟨hs, c2⟩, c5⟩, c3⟩, c4⟩⟩ <;>
    have hs := beq_iff_eq.1 hs <;> have h1 := co c1 <;> rw [hsmall] at h1
  · -- a page
    have h2 := co c2
    rw [hpg] at h2
    exact .inl ⟨by simpa using h1, of_decide_eq_false h2, _,
      page_edge h hS8 C (of_decide_eq_false h2) hA2 (f1 277 (by decide)) hs (hed _ rfl hs) hw (beq_iff_eq.1 hpB)
      (fun q hq ↦ of_decide_eq_true (List.all_eq_true.1 ho q hq)) c4 hl, cols c3⟩
  · -- no page
    have h2 := co c2
    rw [hpg] at h2
    refine .inr (.inl ⟨by simpa using h1, _,
      edge4 h hS8 C hA2 rfl rfl (Nat.zero_le _) (t := { e := { B := c2341 } }) rfl rfl hs (hed _ rfl hs) hw
          (of_decide_eq_true hpB)
      (fun q hq ↦ of_decide_eq_true (List.all_eq_true.1 ho q hq)) hl, cols c3, (gOf_some c4).trans ?_⟩)
    unfold page0
    rw [ite_eq_left (of_decide_eq_true h2)]
    rfl
  · -- the inline fill
    obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2331 } }) ho (.inl hs) rfl
    exact .inr (.inr (.inl ⟨by simpa using h1, _,
      edge4 h hS8 C hA2 rfl rfl (Nat.zero_le _) (t := { e := { B := c2331 } }) rfl rfl hs (hed _ rfl hs) hw
      o1 o2 hl, cols c3, (gOf_some c4).trans hshr⟩))
  · -- the pool
    obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2191 } }) ho (.inl hs) rfl
    have h2 : 2 ≤ T := by
      have h5 := co c5
      have ht := hB.counts
      have h5 : CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g1 85) (g1 84)) (BitVec.ofNat 64 2) = false := h5
      rw [k 85 (by decide), k 84 (by decide)] at h5
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add,
          BitVec.toNat_ofNat,
        Width.bits] at h5
      have := Nat.mod_le ((g 85).toNat + (g 84).toNat) (2 ^ 64)
      omega
    exact .inr (.inr (.inr ⟨h2, by simpa using h1, _,
      edge4 h hS8 C hA2 rfl rfl (Nat.zero_le _) (t := { e := { B := c2191 } }) rfl rfl hs (hed _ rfl hs) hw
      o1 o2 hl, cols c3, (gOf_some c4).trans hshr⟩))

/-- **To the loop's head from a page** (2164 to 2341). -/
theorem page_small (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (H : Page4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba st) : Eventually (step1 Host.exe)
      (fun st' ↦ Small4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba st') st := by
  obtain ⟨hsm, hsz, g, hA, G⟩ := H
  refine AtT.walkB hp hA m1_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkM1, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨ho, hs'⟩, c1⟩, c2⟩ := hc
  have hs' := beq_iff_eq.1 hs'
  rcases hlf with ⟨j, hs, hj, hb, -⟩ | ⟨t, hs, ht, hok⟩ | ⟨t, l', hs, -⟩
  · cases hb
  · rw [Stop.at.inj (hs.symm.trans hs')] at ht
    obtain rfl := Option.some.inj ht
    obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2341 } }) ho (.inl hs') rfl
    refine .done _ ⟨hsm, _, edge4 h hS8 C hA rfl rfl (Nat.zero_le _) (t := { e := { B := c2341 } }) rfl rfl hs' hok
        (edge_writes hok) o1 o2 hl,
      fun c hc ↦ (gOf_same (List.all_eq_true.1 c2 c (List.mem_range.2 hc))).trans (G c hc), (gOf_some c1).trans ?_⟩
    obtain ⟨⟨-, -, -, -, h5⟩, -⟩ := cells_at h hS8 hA.p.past
    have h0 := (h5 0 (Nat.pos_of_ne_zero hsz)).2.1
    have hal : (c2164.envAt cd g st.data).base 24 = a.pagesBuf := by
      have e1 := hA.aliasA (.load 1 8 8) 24 0 (by decide +kernel)
      obtain ⟨⟨-, -, ⟨cap, -, v1, -⟩, -⟩, -⟩ := cells_at h hS8 hA.p.past
      have e2 : (Sym.load 1 8 8).eval (c2164.envAt cd g st.data) = a.pagesBuf :=
          (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (v := a.pagesBuf.toNat)
        (by
        show WordAt st.data.dmem (g 18 + BitVec.ofNat 64 8) 8 _
        rw [(hA.p.base C).base.2.1]
        exact ProverAsm.Bus.X64.wordAt_of_usizeAt v1)).trans (self64 _).symm
      rw [e2] at e1
      exact (e1.trans (BitVec.add_zero _)).symm
    unfold page0
    rw [ite_eq_right hsz]
    refine (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (v := (a.pages 0).toNat) ?_).trans (self64 _).symm
    show WordAt st.data.dmem ((c2164.envAt cd g st.data).base 24 + BitVec.ofNat 64 0) 8 _
    rw [hal]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt h0
  · rcases hs with hs | hs <;> rw [hs'] at hs <;> cases hs

/-- **To the loop's head** (2341 to 2348). -/
theorem loop_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (H : Small4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba st) : Eventually (step1 Host.exe)
      (fun st' ↦ Head4 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba 0 st') st := by
  obtain ⟨hsm, g, hA, G, h64⟩ := H
  obtain ⟨h24, hlt⟩ := len_ghost h (hA.p.base C)
  have hno : noCell.eval (c2341.envAt cd g st.data) = decide (a.mem.len = 0) :=
    eq_eval (E := c2341.envAt cd g st.data) (x := .var 24) (y := .lit 0) h24 (n := 0) rfl hlt (by decide)
  refine AtT.walkB hp hA m2_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  have co := fun {c : SBool} {v : Bool} (hq : lf.conds.contains (c, v) = true) ↦
      mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hq)
  simp only [chkM2, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨ho, hc⟩ := hc
  rcases hc with ⟨-, c0⟩ | ⟨⟨⟨hs', -⟩, c1⟩, c2⟩
  · have h1 := co c0
    rw [hno] at h1
    have := of_decide_eq_true h1
    have := C.pos
    omega
  have hs' := beq_iff_eq.1 hs'
  rcases hlf with ⟨j, hs, hj, hb, -⟩ | ⟨t, hs, ht, hok⟩ | ⟨t, l', hs, -⟩
  · cases hb
  · rw [Stop.at.inj (hs.symm.trans hs')] at ht
    obtain rfl := Option.some.inj ht
    obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2348 } }) ho (.inl hs') rfl
    have ks : ∀ j ∈ [264, 268, 269, 270, 271], gOf (σB { B := c2348 } lf.S) (c2341.envAt cd g st.data) j = g j :=
      fun j hj ↦ gOf_same (List.all_eq_true.1 c2 j hj)
    exact .done _ ⟨_, edge4 h hS8 C hA rfl rfl (Nat.zero_le _) (t := { e := { B := c2348 } }) rfl rfl hs' hok
        (edge_writes hok) o1 o2 hl,
      fun c hc ↦ (ks _ (by simp; omega)).trans (G c hc), (ks 264 (by decide)).trans h64, gOf_some c1, C.pos⟩
  · rcases hs with hs | hs <;> rw [hs'] at hs <;> cases hs

/-- **The end of the fill by blocks** (2336 to 2382). -/
theorem blocks_end (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hA : AtT cd m0 c2336 (fun g d ↦ ∃ l σ, C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g d wins b l σ ba) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g, AtT cd m0 c2382 (fun g d ↦ ∃ l σ, C5 Q rt S σ0 T pool wp cell sc a cd tb
        m0 κ g d wins b l σ ba) g st')
      st := by
  obtain ⟨l, σ, C⟩ := hA.p
  have hA1 := hA.imp C.start
  refine AtT.walkB hp hA1 m7_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  simp only [chkM7, Bool.and_eq_true] at hc
  obtain ⟨ho, hs'⟩ := hc
  have hs' := beq_iff_eq.1 hs'
  rcases hlf with ⟨j, hs, hj, hb, -⟩ | ⟨t, hs, ht, hok⟩ | ⟨t, l', hs, -⟩
  · cases hb
  · rw [Stop.at.inj (hs.symm.trans hs')] at ht
    obtain rfl := Option.some.inj ht
    obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2382 } }) ho (.inl hs') rfl
    have E := edge5 h hS8 C hA1 rfl rfl (Nat.zero_le _) (t := { e := { B := c2382 } }) rfl rfl hs' hok o1 o2 hl
    exact .done _ ⟨_, E.imp ⟨l, σ, C.restart E.p⟩⟩
  · rcases hs with hs | hs <;> rw [hs'] at hs <;> cases hs

end

end

#guard_axioms len_step
#guard_axioms page_small
#guard_axioms loop_step
#guard_axioms blocks_end

end ProverAsm.Layout.X64.Build.Back
