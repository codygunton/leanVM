module

public import ProverAsm.Layout.X64.Build.Back.EndSteps
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Runtime.X64.CallRule

/-!
# The build's end (S6) (x86-64): the execution's move

`move_call`: from the cut after `g_powers`' `free` (2624), the `memcpy` of the execution's 296 bytes to `480(%rsp)`
(2631), to the cut after it (2632): the facts `EndM`, with the start's blocks but the steps' still to give back.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

@[expose] public section

/-- The start's blocks that the end gives back. -/
def remL (a : BuildArgs) : List (BitVec 64 × Nat) := pagesL a ++ vecL a ++ urL a

/-- **The facts after `g_powers`' `free`** (2624). -/
def EndG [Host] (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64)
    (m0 : MachineData) (xs : (Nat → BitVec 64) → List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ fr l σ, (fr ++ remL a).Perm a.taken ∧ EndF Q rt S σ0 T pool wp cell sc a cd tb m0 (xs g) fr l σ g d

/-- The `memcpy`'s target. -/
def tgtM : Tgt := { e := { B := c2632, call := some "memcpy", resM := resEx, clim := [(0, 488, 784)] } }

end

public section

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
      {st st1 : MachineState} {q : BitVec 64}

/-- What the build reads of the caller's objects is off the blocks that it gives back, and off `IN_TASK`. -/
theorem reads_off (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m0)
    (hq : InRange r.1 r.2 q) : ¬ InRegions a.taken q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
    ¬ Fragment.InFrag m0 2888 q ∧
      ¬ scratchRet m0 S q := by
  have hpw := (List.pairwise_append.1 h.front_pw).1
  obtain ⟨h1, -, h2⟩ := List.pairwise_append.1 hpw
  have nw : ∀ {x}, x ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken →
      NoWrap x.1 x.2 := fun hx ↦
    (h.entry (List.mem_append_left _ (List.mem_append_left _ hx))).1.1
  have hr1 := List.mem_append_left [(tb + addrOf inTaskDtpoffLabel, 1)] hr
  have hs : ¬ scratchRet m0 S q := Fragment.not_scratchRet_of_offStack h.rtPre.1
    (h.entry (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left a.taken hr1)))).1 hq
  refine ⟨fun ⟨b, hb, hin⟩ ↦ Fragment.not_apart (nw (List.mem_append_left _ hr1)) (nw (List.mem_append_right _ hb)) hq
      hin (h2 r hr1 b hb), fun hin ↦
    ?_,
    fun hf ↦ ?_, hs⟩
  · exact Fragment.not_apart (nw (List.mem_append_left _ hr1))
      (nw (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))) hq
      hin
      ((List.pairwise_append.1 h1).2.2 r hr _ (List.mem_singleton_self _))
  · by_cases hlt : (rspOf m0).toNat ≤ q.toNat
    · refine h.apartFrame q ⟨_, List.mem_singleton_self _, ?_⟩ ⟨r, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hr1)), hq⟩
      have h2 := h.frame.inFrag_iff.1 hf
      exact (frame_iff h).2 (by omega)
    · refine hs ?_
      have h1 := h.rtPre.1.1
      have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
      have h8 := h.frame.1
      have h3 := h.frame.inFrag_iff.1 hf
      unfold scratchRet
      rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
      omega

/-- **The execution's 296 bytes** are as at the start. -/
theorem exec_same (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {d : MachineData}
    (f1 : ∀ b ∈ fr, b ∈ a.taken)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d) {i : Nat}
    (hi : i < 296) :
    d.dmem.get? (proveBuildLoc.exec m0 + BitVec.ofNat 64 i) = m0.dmem.get? (proveBuildLoc.exec m0 + BitVec.ofNat 64
        i) := by
  have hrE : (proveBuildLoc.exec m0, 296) ∈ buildReads proveBuildLoc m0 := List.mem_cons_self
  have hin := inR (proveBuildLoc.exec m0) hi
  obtain ⟨o1, o2, -, -⟩ := reads_off h hS8 hrE hin
  exact arg_same h hS8 P (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hrE))) hin
      (execAt_mapped h.args.1 i hi)
    (fun ⟨b, hb, hx⟩ ↦ o1 ⟨b, f1 b hb, hx⟩) o2

/-- **The execution's `memcpy`.** -/
theorem move_call (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hcpy : MemcpySpec rt Sr)
    (hA : AtT cd m0 c2624 (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦ []) g st) {lf : Leaf}
    (hstop : lf.stop = .call "memcpy" 2632)
    (hok : callT c2624 limF tgtM lf.S = true) (rsp : lf.S.reg .rsp = some (.ptr 0 0)) (rdi : lf.S.reg .rdi = some
    (.ptr 0 488))
    (rsi : lf.S.reg .rsi = some (.ptr 1 0)) (rdx : lf.S.reg .rdx = some (.lit 296))
    (h271 : ((σB tgtM.e lf.S).lookup 271 == some (.load 1 288 8)) =
      true)
    (ho : ∀ p ∈ σB tgtM.e lf.S, 271 ≤ p.1) (hrs : c2632.rs.length ≤ pB (σB tgtM.e lf.S) (exOf [] resEx) c2624 c2632)
    (hl : lf.Holds (c2624.envAt cd g st.data) cd st1) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtT cd m0 c2632 (EndM Q rt S σ0 T pool wp cell sc a cd tb m0 (remL a))
        g'
        st2) st1 := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨fr, l, σ, hp, HE⟩ := hA.p
  obtain ⟨f1, -, -⟩ := rem_facts h hp
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hstop] at hpc
  have h0 : c2624.rs[0]? = some (17, 2888 + 8) := rfl
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := HE.base.2.2.2.1
  have h18 : g 18 = proveBuildLoc.exec m0 := HE.base.2.1
  have hr0 := Fragment.region0 hA h0 st.data
  have hb0 : (c2624.envAt cd g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA h0 st.data
  have hb1 : (c2624.envAt cd g st.data).base 1 = proveBuildLoc.exec m0 := h18
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf (callT_writes hok)
  have P1 := HE.past.own_write h hS8 (fun _ h ↦ h) (fun _ h ↦ h.elim) hk hso fun q hq ↦
      (inLimF h hA h0 rfl h56 hq).imp_right .inl
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA h0 hm rsp
  have hpre := P1.pre h hSr hrsp1
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have h8 := h.frame.1
  have hfb := Fragment.fragBase_toNat (m := m0) h8
  -- the execution
  have hrE : (proveBuildLoc.exec m0, 296) ∈ buildReads proveBuildLoc m0 := List.mem_cons_self
  have hrE' : (proveBuildLoc.exec m0, 296) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++
      a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hrE))
  have hmE := execAt_mapped h.args.1
  have hnE : NoWrap (proveBuildLoc.exec m0) 296 := (h.entry (List.mem_append_left _ hrE')).1.1
  have ex : ∀ {d : MachineData}, PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦
      False) σ d → ∀ i < 296,
      d.dmem.get? (proveBuildLoc.exec m0 + BitVec.ofNat 64 i) = m0.dmem.get? (proveBuildLoc.exec m0 + BitVec.ofNat 64
          i) := fun P _ hi ↦
    exec_same h hS8 f1 P hi
  -- the call's arguments
  have hrdi : reg st1.data .rdi = rspOf m0 + BitVec.ofNat 64 480 := by
    refine (hm.regs _ _ rdi).trans ?_
    show (c2624.envAt cd g st.data).base 0 + BitVec.ofInt 64 488 = _
    rw [hb0, show BitVec.ofInt 64 488 = BitVec.ofNat 64 488 from rfl, Fragment.fragBase_add m0 (by decide)]
  have hrsi : reg st1.data .rsi = proveBuildLoc.exec m0 := by
    refine (hm.regs _ _ rsi).trans ?_
    show (c2624.envAt cd g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 296 := hm.regs _ _ rdx
  have fN : ∀ {i}, i < 2888 → (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := fun hi ↦
      toNat_add_ofNat _ _ (by omega)
  have fin : ∀ {q}, InRange (rspOf m0 + BitVec.ofNat 64 480) 296 q → Fragment.InFrag m0 2888 q ∧ (rspOf m0).toNat + 480
      ≤ q.toNat ∧
      q.toNat < (rspOf m0).toNat + 776 := fun hq ↦ by
    rw [Sym.inRange_iff (by rw [fN (by decide)]; omega), fN (by decide)] at hq
    exact ⟨h.frame.inFrag_iff.2 (by omega), by omega, by omega⟩
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sr ∧ DataRule rt (CopyMem Sr st1.data) st1.data := by
    refine ⟨?_, hpre.1, .of_rt (.of (by rw [hrsp1, Fragment.fragBase_toNat h.2.2.1.1]; have : (rspOf m0).toNat % 16 = 0 := h.2.1; have := h.2.2.1.1; omega) (hm.df.trans HE.base.1)) hpre fun q hq ↦ ?_⟩
    swap
    · rw [hrdi, hrdx] at hq
      exact (P1.inFrag h hS8 (fin hq).1).2.1
    simp only [MemcpyPre, hrdi, hrsi, hrdx, show (BitVec.ofNat 64 296).toNat = 296 from rfl]
    refine ⟨ProverAsm.Runtime.LibcWitness.stackOk_zero hpre.1, fun i hi ↦ (P1.inFrag h hS8 (fin (inR _ hi)).1).2.2,
        fun i hi ↦ ?_, ?_, hnE, ?_, ?_⟩
    · rw [ex P1 i hi]
      exact hmE i hi
    · unfold NoWrap
      rw [fN (by decide)]
      omega
    · exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hx ↦
        (reads_off h hS8 hrE (inR _ hi)).2.2.1 (fin hx).1
    · unfold Apart
      rw [fN (by decide), hrsp1, hfb]
      omega
  have ho2 : ∀ {q}, ([264, 265, 266, 267, 268] : List Nat).contains q = false → ∀ (d2 : MachineData),
      gC (σB tgtM.e lf.S) [] resEx (c2624.envAt cd g st.data) d2 q = gOf (σB tgtM.e lf.S) (c2624.envAt cd g st.data)
          q := fun {q} hq d2 ↦
    gC_gok _ _ _ _ d2 q hq
  refine (hA.call (t := tgtM) (P' := EndM Q rt S σ0 T pool wp cell sc a cd tb m0 (remL a)) hm hok hpc rfl hcpy hPc
      fun st2
      hq ↦ ?_).mono
    fun _ ⟨g', _, hA'⟩ ↦ ⟨g', hA'⟩
  obtain ⟨⟨⟨dm, hpost, hsc⟩, hk12⟩, hdf2⟩ := hq
  simp only [MemcpyPost, hrdi, hrsi, hrdx, show (BitVec.ofNat 64 296).toNat = 296 from rfl] at hpost
  obtain ⟨-, hbytes, hsame, hsaved⟩ := hpost
  have h12 : SameOutside st1.data.dmem st2.data.dmem fun q ↦ InRange (rspOf m0 + BitVec.ofNat 64 480) 296 q ∨
      scratch st1.data Sr q := fun q hq ↦
    (hsc q fun h ↦ hq (.inr h)).trans (hsame q fun h ↦ hq (.inl h))
  have hsS : ∀ {q}, scratch st1.data Sr q → scratchRet m0 S q ∧ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q :=
      fun hq ↦
    ⟨Fragment.callee_scratchRet h.rtPre.1 hSr hrsp1 (ProverX64V3Clmul.Trace.scratchRet_of_scratch hq),
      (Fragment.callee_scratch h.rtPre.1 hSr hrsp1 hq).1⟩
  have P2 := P1.own_write h hS8 (Ex2 := fun _ ↦ False) (fun _ h ↦ h) (fun _ h ↦ h.elim) hk12 h12 fun q hq ↦
    hq.elim (fun hq ↦ .inl (fin hq).1) fun hq ↦ .inr (.inr (.inl (hsS hq).1))
  have hsb := Fragment.sub_toNat (x := rspOf m0) h.rtPre.1.1
  have notS : ∀ {i}, i < 2888 → ¬ scratch st1.data Sr (rspOf m0 + BitVec.ofNat 64 i) := fun hi hs ↦ by
    have h1 := h.rtPre.1.1
    have := (hsS hs).2
    rw [Sym.inRange_iff (by rw [hsb]; omega), hsb, fN hi] at this
    omega
  have hmv : ∀ i < 296, st2.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 (480 + i)) = m0.dmem.get? (proveBuildLoc.exec m0
      + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
    have hb := hbytes i (by simp [NativeRustcX64.bytesOf]; omega)
    rw [hsc _ (notS (by omega)), ← add_ofNat_add]
    refine hb.trans ?_
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hmE i hi)
    rw [ex P1 i hi, hx]
    rfl
  refine ⟨_, h12, fun q _ hmq ↦ hk12 q hmq, hsaved.1, fun r b n hr i hi hW ↦ ?_, fresh2_none hrs, fun _ hq ↦
      absurd hq List.not_mem_nil,
    fun _ hq ↦ absurd hq List.not_mem_nil, ?_⟩
  · have hnb := hA.wf.noWrap r b n hr
    have hbi : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hW with hW | hW
    · obtain ⟨-, w1, w2⟩ := fin hW
      by_cases h0r : 0 = r
      · subst h0r
        rw [show (c2624.envAt cd g st.data).regions[0]? = _ from hr0] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        exact ⟨_, List.mem_singleton_self _, _, _, hr0, by simp only; omega, by simp only; omega⟩
      · have := hA.wf.disjointOf 0 r _ _ _ _ (show 0 ∉ c2624.ro by decide +kernel) h0r hr0 hr
        exfalso
        omega
    · exfalso
      have hlt : r < 23 := by
        have hr' : (c2624.regions g)[r]? = some (b, n) := hr
        rw [Cut.regions_get] at hr'
        rcases Nat.lt_or_ge r 23 with h | h
        · exact h
        · rw [List.getElem?_eq_none (show c2624.rs.length ≤ r from h)] at hr'
          cases hr'
      rcases regF_cls hA (rest := []) rfl rfl HE.base HE.con0 HE.con1 hr hlt hi with hx | ⟨x, hx, hin⟩
      · exact (keep_off h hS8 hx).2.2 (hsS hW).2
      · obtain ⟨wins, b', ba, -, -, e3⟩ := HE.ex
        have hx' : x ∈ [] ++ blocksW g ba (bcF a (winsB a wins) b') := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp [blocksW]
        exact (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T)
            (e3.byte hx' hin).2.1)).2.2
          (hsS hW).1
  · have he : ∀ j < 271, ([264, 265, 266, 267, 268] : List Nat).contains j = false →
        gC (σB tgtM.e lf.S) [] resEx (c2624.envAt cd g st.data) st2.data j = g j := fun j hj hn ↦
            (ho2 hn _).trans (gOf_low ho _ hj)
    have he2 : ∀ j < 264, gC (σB tgtM.e lf.S) [] resEx (c2624.envAt cd g st.data) st2.data j = g j := fun j hj ↦
        he j (by omega) (by simp; omega)
    have hby : BytesAt st2.data.dmem (rspOf m0 + BitVec.ofNat 64 480) (NativeRustcX64.bytesOf m0.dmem
        (proveBuildLoc.exec m0) 296) := fun i hi ↦ by
      have hi' : i < 296 := by simpa [NativeRustcX64.bytesOf] using hi
      rw [add_ofNat_add, hmv i hi']
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hmE i hi')
      rw [hx]
      rfl
    have mw : ∀ {o v : Nat}, o + 8 ≤ 296 → UsizeAt m0.dmem (off (proveBuildLoc.exec m0) o) v →
        word st2.data.dmem ((c2624.envAt cd g st.data).base 0 + BitVec.ofNat 64 (488 + o)) = BitVec.ofNat 64 v :=
            fun {o v} ho hv ↦ by
      have := ProverAsm.Bus.X64.UsizeAt.of_bytesOf hby ho hv
      rw [off, add_ofNat_add] at this
      rw [hb0, Fragment.fragBase_add m0 (by omega), show 488 + o - 8 = 480 + o by omega]
      exact ProverAsm.Bus.X64.word_of_usizeAt this
    obtain ⟨⟨-, -, ⟨cap, -, c2, c3, -⟩, -⟩, e2, e3, e4, -, -, -, e8⟩ := h.args.1
    refine ⟨fr, l, σ, hp, HE.next (xs := []) (ys := []) (fun j hj ↦ he2 j (by omega)) (he2 214 (by decide)) hdf2 P2
        fun x hx0 hf hxl _ ↦
      ⟨hf.1, fun q hq ↦ ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hmv⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
      have hlo := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T)
          (hf.2.2.2.2 i hi))
      exact (h12 _ fun hw ↦ hw.elim (fun hw ↦ hlo.1 (fin hw).1) fun hw ↦ hlo.2.2 (hsS hw).1).trans
        (hso _ fun hw ↦ (inLimF h hA h0 rfl h56 hw).elim hlo.1 hlo.2.1)
    · show word st2.data.dmem ((c2624.envAt cd g st.data).base 0 + BitVec.ofNat 64 488) = _
      exact mw (o := 0) (by decide) (by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact e2)
    · show word st2.data.dmem ((c2624.envAt cd g st.data).base 0 + BitVec.ofNat 64 496) = _
      rw [mw (o := 8) (by decide) c2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show word st2.data.dmem ((c2624.envAt cd g st.data).base 0 + BitVec.ofNat 64 504) = _
      exact mw (o := 16) (by decide) c3
    · show word st2.data.dmem ((c2624.envAt cd g st.data).base 0 + BitVec.ofNat 64 520) = _
      exact mw (o := 32) (by decide) e3
    · show word st2.data.dmem ((c2624.envAt cd g st.data).base 0 + BitVec.ofNat 64 528) = _
      rw [mw (o := 40) (by decide) e4, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · refine ((ho2 (by decide) _).trans (gOf_some h271)).trans ?_
      refine ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' ?_
      rw [hb1]
      refine (ProverAsm.Bus.X64.wordAt_of_usizeAt e8).of_agree fun j hj ↦ ?_
      rw [off, add_ofNat_add]
      exact ex HE.past _ (by omega)

end

end

#guard_axioms ProverAsm.Layout.X64.Build.Back.move_call

end ProverAsm.Layout.X64.Build.Back
