module

public import ProverX64V3Clmul.Execute.Links.Push
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Link.Insert

/-!
# `link` under a run (x86-64): an element pushed onto a key's `Vec`

- `hit_stage`: at the bucket found, the machine loads the `Vec`'s length and compares it with the capacity: to the push, or to the growth when full.
- `grow_stage`: `grow_one` on a full `Vec`: a step to the same table with the `Vec`'s block regrown.
- `push_stage`: the element written, the length one up.
- `push_half`: the whole of `entry(x).or_default().push(y)`, from the probe's first group to the copy's end.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Link

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor GrownPost RawVecAt)
open ProverAsm.Runtime.HashTable (foldHash32)
open ProverX64V3Clmul.Execute.Links
open ProverX64V3Clmul.Execute.SegRun (linkBucket)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange vec_agree wAgree0 wAgreeOff
  not_both_off base_off apart_of_bytes disjoint_replace GrowOneL)
open ProverX64V3Clmul.Execute.WalkMem (u32GrowOneLabel)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome toNat_add_of_lt)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Pool.Fixups (H2At load_eval wordAt_lt)

public section

variable [Host] {E : RunCfg} {c : LCtx} {x y : UInt32} {r9 ctrl : BitVec 64} {g : LinkG}
  {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {σ : RtState}
  {mp : UInt32 → Option (List Nat)} {lvh : Nat → VecHdr} {i : Nat}

/-- **`grow_one` on the links held**: bucket `i`'s `Vec` in a larger block, its elements kept. -/
theorem LE.grownE {m m' : MachineData} (H : LE E c σ m.dmem ctrl g mp lvh) (G : c.Geo)
    (hrsp : rspOf m = c.F) (hi : i ≤ g.mask) (hf : g.Full i)
    (hrdi : reg m .rdi = linkBucket ctrl i + 8#64) (hfull : (lvh i).cap.toNat = (g.val i).length)
    (hp : GrowOnePostFor 4 4 c.rt c.S σ (lvh i) m m') :
    ∃ σ' lvh', LStep c σ (lb ctrl g lvh) σ' (lb ctrl g lvh') m m' ∧
      LE E c σ' m'.dmem ctrl g mp lvh' ∧ (g.val i).length < (lvh' i).cap.toNat := by
  obtain ⟨σ', lvh', h1, h2, h3⟩ := H.regrown G hrsp hi hf hrdi hfull.ge (fun n hn ↦ by omega) hp
  exact ⟨σ', lvh', h1, H.step h1 h2 fun h0 ↦ ⟨h0, rfl⟩, by omega⟩

/-- **At the bucket found.** -/
theorem hit_stage (hp : Placed code k) (W : Walks code jt cuts c.L) (G : c.Geo) (A : LAcc E c)
    (st : MachineState) (H : LE E c σ st.data.dmem ctrl g mp lvh) (B : Body c x y r9 st.data)
    (h14 : reg st.data .r14 = c.a) (hi : i ≤ g.mask) (hf : g.Full i)
    (hbR : reg st.data c.L.bR = ctrl - BitVec.ofNat 64 (32 * i))
    (hpc : st.pc = Host.addrOf (k + c.L.hit)) :
    Eventually E.tr (fun st' ↦ st'.data.dmem = st.data.dmem ∧ Body c x y r9 st'.data ∧
      VecRegs c ctrl g i st'.data ∧
      (((g.val i).length < (lvh i).cap.toNat ∧ st'.pc = Host.addrOf (k + c.L.push)) ∨
        ((lvh i).cap.toNat = (g.val i).length ∧ st'.pc = Host.addrOf (k + c.L.grow)))) st := by
  have hoB := H.off_bucket G (H.mask_ne hi hf) hi
  let env := lenv c.F c.a c.L.sz st.data [(linkBucket ctrl i, 32)] [2]
  have hwf : env.WFRo := lenv_wf (H.base G) (by simpa using hoB)
    (fun i hi hro ↦ by simp at hi; subst hi; exact absurd (List.mem_singleton_self 2) hro)
  have hin : OIn E env := lenv_in (A.frame G) A.self (.read fun _ hj ↦ (H.bucket A (H.mask_ne hi hf) hi hj).1)
  have hb2 : env.base 2 = linkBucket ctrl i := lenv_base (r := 0) rfl
  have hm : Match env c.L.bktS st.data := by
    refine match_body (rs := [(linkBucket ctrl i, 32)]) (noSelf := false) ⟨rfl, trivial⟩ B.rsp
      (fun _ ↦ h14) ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data c.L.bR = env.base 2 + BitVec.ofInt 64 32
    rw [hbR, hb2]
    exact bucket_alias ctrl i
  obtain ⟨w8, -, w24⟩ := bucket_words H.toLH hi hf
  have hle := (H.tab.hdr i hi hf).2.2.2
  have hcap : (Sym.load 2 8 8).eval env = BitVec.ofNat 64 (lvh i).cap.toNat :=
    load_eval (by rw [hb2]; exact w8)
  have hlen : (Sym.load 2 24 8).eval env = BitVec.ofNat 64 (g.val i).length :=
    load_eval (by rw [hb2]; exact w24)
  have hz : Lay.zCap.eval env = !decide ((g.val i).length = (lvh i).cap.toNat) := by
    show (!CmpOp.apply .eq .W64 _ _) = _
    rw [hlen, hcap]
    simp only [CmpOp.apply, low_W64]
    congr 1
    have h1 := (lvh i).cap.isLt
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
  have leaf : ∀ {S : SState} {st' : MachineState}, Match env S st'.data →
      ok (!c.L.last) 8 c.L.yk [] [(c.L.iR, .load 2 24 8), (c.L.bR, .ptr 2 32)] [] S = true →
      st'.data.dmem = st.data.dmem ∧ Body c x y r9 st'.data ∧ VecRegs c ctrl g i st'.data := by
    intro S st' hm' hS
    have O := OkAt.of hm' hS
    refine ⟨hm'.dmem_eq_ro hwf O.mem, ⟨by rw [O.rsp, lenv_base0]; rfl, ?_, ?_, fun h9 ↦
      (O.ks _ (r9_yk h9)).trans (B.r9 h9), hm'.df.trans B.df⟩, ⟨hi, hf, fun hl ↦
      (O.r14 (by rw [hl]; rfl)).trans lenv_base1, ?_, (O.rv (c.L.iR, _) List.mem_cons_self).trans hlen⟩⟩
    · rw [O.ks _ (by simp [Lay.yk])]; exact B.kR
    · rw [O.ks _ (by simp [Lay.yk])]; exact B.yR
    · rw [O.rv (c.L.bR, .ptr 2 32) (by simp)]
      show env.base 2 + BitVec.ofInt 64 32 = _
      rw [hb2]
      exact (bucket_alias ctrl i).symm
  refine walk_acc A.ok hp W.hit hwf hin (by simp [Lay.hitE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st' hm' hc hpc' ↦ ?_, fun S hS st' hm' hc hpc' ↦ ?_, trivial⟩
  · obtain ⟨h1, h2, h3⟩ := leaf hm' hS
    simp only [CondsOk, AllOf, hz, Bool.not_eq_true', decide_eq_false_iff_not, and_true] at hc
    exact .done _ ⟨h1, h2, h3, .inl ⟨by omega, hpc'⟩⟩
  · obtain ⟨h1, h2, h3⟩ := leaf hm' hS
    simp only [CondsOk, AllOf, hz, Bool.not_eq_false', decide_eq_true_eq, and_true] at hc
    exact .done _ ⟨h1, h2, h3, .inr ⟨hc.symm, hpc'⟩⟩

/-- **A full `Vec` regrown.** -/
theorem grow_stage (hp : Placed code k) (W : Walks code jt cuts c.L) (G : c.Geo) (A : LAcc E c)
    (hgo : GrowOneL E u32GrowOneLabel 4 4 c.rt c.S)
    (st : MachineState) (H : LE E c σ st.data.dmem ctrl g mp lvh) (B : Body c x y r9 st.data)
    (V : VecRegs c ctrl g i st.data) (hfull : (lvh i).cap.toNat = (g.val i).length)
    (hfit : AnyStop E ∨ ProverX64V3Clmul.Runtime.GrowFits 4 (lvh i)) (hpc : st.pc = Host.addrOf (k + c.L.grow)) :
    Eventually E.tr (fun st' ↦ (∃ σ' lvh',
      LStep c σ (lb ctrl g lvh) σ' (lb ctrl g lvh') st.data st'.data ∧
      LE E c σ' st'.data.dmem ctrl g mp lvh' ∧ Body c x y r9 st'.data ∧ VecRegs c ctrl g i st'.data ∧
      (g.val i).length < (lvh' i).cap.toNat ∧ st'.pc = Host.addrOf (k + c.L.push)) ∨ E.Stp st')
      st := by
  have hwfb := W.wf
  simp only [Lay.wfB, Bool.and_eq_true, List.all_cons, List.all_nil, and_true] at hwfb
  obtain ⟨⟨⟨⟨csk, csy, csh, cst, csb, csi, cs14, cs15, cs13⟩, -⟩, -⟩, hk9⟩ := hwfb
  let env := lenv c.F c.a c.L.sz st.data [] [] (Host.addrOf (k + c.L.growRet)).toBitVec
  have hwf : env.WFRo := lenv_wf (H.base G) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hin : OIn E env := lenv_in (A.frame G) A.self .nil
  have hm : Match env c.L.growS st.data := match_body (rs := []) (noSelf := c.L.last) trivial B.rsp
    V.r14 trivial trivial trivial trivial
  refine walk_acc A.ok hp W.grow hwf hin ⟨rfl, trivial⟩ hpc hm ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  obtain ⟨hk1, hw1⟩ := ret_writes hwf G.top O
  have hrsp1 : rspOf st1.data = c.F := by rw [O.rsp, lenv_base0]; exact ofInt0 _
  have hrdi1 : reg st1.data .rdi = linkBucket ctrl i + 8#64 := by
    rw [O.rv (.rdi, _) List.mem_cons_self]
    show BinOp.apply .add .W64 (reg st.data c.L.bR) (BitVec.ofNat 64 18446744073709551592) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [V.bR, bucket_alias, show BitVec.ofInt 64 32 = 32#64 from rfl, BitVec.add_assoc]
    congr 1
  have hdf1 : st1.data.df = false := hm1.df.trans B.df
  obtain ⟨hs1, H1⟩ := H.keepE G hk1 fun p hp ↦ hw1 p fun h ↦ hp (ret_wr G h)
  obtain ⟨hlab, hret⟩ := hpc1
  have hrun := hgo σ (lvh i) st1.data ⟨growPre H1.toLH G hrsp1 hdf1 V.le V.full hrdi1, H1.growIn A G hrsp1 V.le V.full hrdi1 hfit⟩
  rw [show st1 = ⟨st1.data, Kraken.label! u32GrowOneLabel⟩ from by rw [← hlab]]
  refine hrun.bindR fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  rw [hret] at hpc2
  rw [hrsp1] at hrsp2
  have hsv : (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ st2.data.df = false := by
    unfold GrowOnePostFor GrownPost at hpost
    obtain ⟨_, _, hrp, -, -, -, -, -, -, -, -, -, -, -, hdf⟩ := hpost
    exact ⟨hrp.1.1, hdf⟩
  obtain ⟨σ', lvh', hs2, H2, hlt⟩ := H1.grownE G hrsp1 V.le V.full hrdi1 hfull hpost
  have hs : LStep c σ (lb ctrl g lvh) σ' (lb ctrl g lvh') st.data st2.data :=
    hs1.trans H.la H.live hs2
  have hreg : ∀ r ∈ [c.L.kR, c.L.yR, c.L.bR, c.L.iR], calleeSaved r = true →
      reg st2.data r = reg st.data r := fun r hr hcs ↦ (hsv.1 r hcs).trans (O.ks r hr)
  have h142 : c.L.last = false → reg st2.data .r14 = c.a := fun hl ↦
    (hsv.1 _ cs14).trans ((O.r14 (by rw [hl]; rfl)).trans lenv_base1)
  have V2 : VecRegs c ctrl g i st2.data := ⟨V.le, V.full, h142, (hreg _ (by simp) csb).trans V.bR,
    (hreg _ (by simp) csi).trans V.iR⟩
  have hkR2 := hreg c.L.kR (by simp) csk
  have hyR2 := hreg c.L.yR (by simp) csy
  rcases W.growRet with he | hgr
  · have h9 : c.L.k9 = false := by simpa [he] using hk9
    rw [he] at hpc2
    exact .done _ (.inl ⟨σ', lvh', hs, H2, ⟨hrsp2, by rw [hkR2]; exact B.kR,
      by rw [hyR2]; exact B.yR, fun h ↦ absurd h (by rw [h9]; decide), hsv.2⟩, V2, hlt, hpc2⟩)
  · let env2 := lenv c.F c.a c.L.sz st2.data [] []
    have hwf2 : env2.WFRo := lenv_wf (H2.base G) (by simp) (fun i hi ↦ absurd hi (by simp))
    have hin2 : OIn E env2 := lenv_in (A.frame G) A.self .nil
    have hm2 : Match env2 c.L.growS st2.data := match_body (rs := []) (noSelf := c.L.last) trivial
      hrsp2 h142 trivial trivial trivial trivial
    refine walk_acc A.ok hp hgr hwf2 hin2 (by simp [Lay.growRetE, AllOf, Stop.RetOk]) hpc2 hm2
      ⟨fun S hS st3 hm3 _ hpc3 ↦ ?_, trivial⟩
    have O3 := OkAt.of hm3 hS
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwf2 O3.mem
    have hs' : LStep c σ (lb ctrl g lvh) σ' (lb ctrl g lvh') st.data st3.data := by
      refine ⟨hs.frame.congr hd3, hs.live, hs.src, fun p h1 h2 ↦ ?_⟩
      rw [hd3]; exact hs.hole p h1 h2
    refine .done _ (.inl ⟨σ', lvh', hs', hd3 ▸ H2, ⟨by rw [O3.rsp, lenv_base0]; rfl, ?_, ?_,
      fun h9 ↦ ?_, hm3.df.trans hsv.2⟩, ⟨V.le, V.full, fun hl ↦
        (O3.r14 (by rw [hl]; rfl)).trans lenv_base1, (O3.ks _ (by simp)).trans V2.bR,
        (O3.ks _ (by simp)).trans V2.iR⟩, hlt, hpc3⟩)
    · rw [O3.ks _ (by simp)]
      show (reg st2.data c.L.kR).toNat % _ = _
      rw [hkR2]; exact B.kR
    · rw [O3.ks _ (by simp)]
      show (reg st2.data c.L.yR).toNat % _ = _
      rw [hyR2]; exact B.yR
    · rw [O3.rv (.r9, .reg .r13) (by simp [h9])]
      show reg st2.data .r13 = _
      refine (hsv.1 _ cs13).trans ?_
      show reg st1.data .r13 = _
      rw [O.rv (.r13, .reg .r9) (by simp [h9])]
      exact B.r9 h9

/-- **An element pushed.** -/
theorem push_stage (hp : Placed code k) (W : Walks code jt cuts c.L) (G : c.Geo) (A : LAcc E c)
    (st : MachineState) (H : LE E c σ st.data.dmem ctrl g mp lvh) (B : Body c x y r9 st.data)
    (V : VecRegs c ctrl g i st.data) (hroom : (g.val i).length < (lvh i).cap.toNat)
    (hpc : st.pc = Host.addrOf (k + c.L.push)) :
    Eventually E.tr (fun st' ↦ ∃ g' : LinkG,
      LStep c σ (lb ctrl g lvh) σ (lb ctrl g' lvh) st.data st'.data ∧
      LE E c σ st'.data.dmem ctrl g'
        (fun k ↦ if k = g.key i then some (g.val i ++ [y.toNat]) else mp k) lvh ∧
      Body c x y r9 st'.data ∧ (c.L.last = false → reg st'.data .r14 = c.a) ∧
      st'.pc = Host.addrOf (k + c.L.fin)) st := by
  have hi := V.le
  have hf := V.full
  have hm0 := H.mask_ne hi hf
  have hT := LH.mem_tblk (ctrl := ctrl) (lvh := lvh) hm0
  have hTn := (H.blk hT).2.1
  have hoB := H.off_bucket G hm0 hi
  set len := (g.val i).length with hlen
  have hcne : (lvh i).cap ≠ 0 := fun h ↦ by rw [h] at hroom; exact absurd hroom (Nat.not_lt_zero _)
  have hvb : ((lvh i).ptr, 4 * (lvh i).cap.toNat) ∈ (lvh i).block 4 := by
    simp only [VecHdr.block, hcne, ↓reduceIte, List.mem_singleton]
  have hvB : ((lvh i).ptr, 4 * (lvh i).cap.toNat) ∈ gBlocks g lvh := mem_gBlocks.2 ⟨i, hi, hf, hvb⟩
  have hvl : ((lvh i).ptr, 4 * (lvh i).cap.toNat) ∈ lb ctrl g lvh := List.mem_append_right _ hvB
  obtain ⟨-, hvn, -, hv63⟩ := H.blk hvl
  dsimp only at hvn hv63
  have hpw := H.disj
  rw [lb, List.pairwise_append, tableBlock_eq hm0] at hpw
  have hbI := bucket_base ctrl hi
  set ea := (lvh i).ptr + BitVec.ofNat 64 (4 * len) with hea
  have hoE : Off c.F c.a c.L.sz st.data.dmem ea 4 := (H.off_blk G hvl).sub (by dsimp only; omega)
    (by decide)
  have aBV : Apart (linkBucket ctrl i) 32 (lvh i).ptr (4 * (lvh i).cap.toNat) := by
    rw [hbI]
    exact apart_symm (apart_sub (apart_symm (hpw.2.2 _ (List.mem_singleton_self _) _ hvB)) hTn
      (by simp only [tblk]; omega) (by decide))
  have aBE : Apart (linkBucket ctrl i) 32 ea 4 := apart_sub aBV hvn (by omega) (by decide)
  let rs : List (BitVec 64 × Nat) := [(linkBucket ctrl i, 32), (ea, 4)]
  let env := lenv c.F c.a c.L.sz st.data rs []
  have hwf : env.WFRo := by
    refine lenv_wf (H.base G) (fun e he ↦ ?_) fun i' hi' _ j hj hne ↦ ?_
    · simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hoB
      · exact hoE
    · have hi2 : i' < 2 := hi'
      have hj2 : j < 2 := hj
      interval_cases i' <;> interval_cases j
      · exact absurd rfl hne
      · exact aBE
      · exact apart_symm aBE
      · exact absurd rfl hne
  have hin : OIn E env := lenv_in (A.frame G) A.self fun r b n h j hj ↦ by
    match r, h with
    | 0, h => cases h; exact (H.bucket A hm0 hi hj).imp_right fun h _ ↦ h
    | 1, h => cases h; exact (H.has_part A hvl (o := 4 * len) (n := 4) (by dsimp only; omega) hj).imp_right fun h _ ↦ h
    | r + 2, h => simp [rs] at h
  have hb2 : env.base 2 = linkBucket ctrl i := lenv_base (r := 0) rfl
  have hb3 : env.base 3 = ea := lenv_base (r := 1) rfl
  obtain ⟨w8, w16, w24⟩ := bucket_words H.toLH hi hf
  have hptr : (Sym.load 2 16 8).eval env = (lvh i).ptr :=
    (load_eval (by rw [hb2]; exact w16)).trans (toNat_ofNat_toNat _)
  have hm : Match env c.L.pushS st.data := by
    refine match_body (rs := rs) (noSelf := c.L.last) ⟨rfl, rfl, trivial⟩ B.rsp V.r14 ⟨?_, trivial⟩
      ⟨?_, trivial⟩ trivial trivial
    · show reg st.data c.L.bR = env.base 2 + BitVec.ofInt 64 32
      rw [V.bR, hb2]
      exact bucket_alias ctrl i
    · dsimp only
      rw [eval_mkAdd64, eval_mkBin, ofInt0, hb3]
      change (Sym.load 2 16 8).eval env + BinOp.apply .mul .W64 (reg st.data c.L.iR)
        (BitVec.ofNat 64 4) = _
      rw [hptr, V.iR]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, Nat.mul_comm]
  refine walk_acc A.ok hp W.push hwf hin (by simp [Lay.pushE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hr2 : env.regions[2]? = some (linkBucket ctrl i, 32) := rfl
  have hr3 : env.regions[3]? = some (ea, 4) := rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hg1 : ∀ p, ¬ InRange (linkBucket ctrl i + BitVec.ofNat 64 24) 8 p → ¬ InRange ea 4 p →
      st1.data.dmem.get? p = st.data.dmem.get? p := by
    intro p n1 n2
    refine hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [O.mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact n1 (inRange_add h1 h2)
    · rw [hr3, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      have := inRange_add (o := 0) h1 h2
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact n2 this
  have hEV : ∀ p, InRange ea 4 p → InRange (lvh i).ptr (4 * (lvh i).cap.toNat) p := fun p hp ↦
    inRange_part hvn (by omega) hp
  have e24 : linkBucket ctrl i + BitVec.ofNat 64 24 = (tblk ctrl g.mask).1 +
      BitVec.ofNat 64 (32 * (g.mask + 1) - 32 * (i + 1) + 24) := by
    rw [hbI, BitVec.ofNat_add, BitVec.add_assoc]
  have h24T : ∀ p, InRange (linkBucket ctrl i + BitVec.ofNat 64 24) 8 p →
      InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p := fun p hp ↦
    inRange_part hTn (by simp only [tblk]; omega) (e24 ▸ hp)
  have hVT : ∀ {p}, InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 p →
      ¬ InRange (lvh i).ptr (4 * (lvh i).cap.toNat) p := fun hp ↦
    not_inRange_of_apart' hTn hvn (hpw.2.2 _ (List.mem_singleton_self _) _ hvB) hp
  have hstep : LStep c σ (lb ctrl g lvh) σ (lb ctrl g lvh) st.data st1.data := H.writes G hk1
    (fun p hp ↦ hg1 p (fun h ↦ hp (.inr ⟨_, hT, h24T p h⟩)) fun h ↦ hp (.inr ⟨_, hvl, hEV p h⟩))
    fun _ ↦ .rfl
  have hd : ∀ {o n p}, o + n ≤ 32 * (g.mask + 1) + g.mask + 1 + 16 →
      (o + n ≤ 32 * (g.mask + 1) - 32 * (i + 1) + 24 ∨
        32 * (g.mask + 1) - 32 * (i + 1) + 32 ≤ o) →
      InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o) n p →
      st1.data.dmem.get? p = st.data.dmem.get? p := fun h1 h2 h3 ↦
    hg1 _ (fun h4 ↦ not_both_off hTn (by simp only [tblk]; omega) (by simp only [tblk]; omega)
      (by omega) h3 (e24 ▸ h4))
      fun h4 ↦ hVT (inRange_part hTn (by simp only [tblk]; omega) h3) (hEV _ h4)
  have hhdr : ∀ p, InRange c.hdr 32 p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦
    hg1 p (fun h ↦ (H.off p (G.wr (.inr hp))).2.2 ⟨_, hT, h24T p h⟩)
      fun h ↦ (H.off p (G.wr (.inr hp))).2.2 ⟨_, hvl, hEV p h⟩
  have hbd : ∀ o n, o + n ≤ 24 → AgreeAt st.data.dmem st1.data.dmem
      (linkBucket ctrl i + BitVec.ofNat 64 o) n := fun o n ho ↦ AgreeAt.of_inRange fun p hp ↦ by
    rw [hbI, BitVec.add_assoc, ← BitVec.ofNat_add] at hp
    exact hd (by omega) (.inl (by omega)) hp
  have hcl := (lvh i).cap.isLt
  have hlenw : WordAt st1.data.dmem (linkBucket ctrl i + BitVec.ofNat 64 24) 8 (len + 1) := by
    refine word_of_write hm1 hr2 (by decide) (v := .bin .add .W64 (.reg c.L.iR) (.lit 1))
      (fun j hj ↦ by rw [O.mem]; exact findWrite_head hj) ?_ (by show _ < 2 ^ 64; omega)
    show (BinOp.apply .add .W64 (reg st.data c.L.iR) (BitVec.ofNat 64 1)).toNat = _
    rw [V.iR]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hel : WordAt st1.data.dmem ea 4 y.toNat := by
    have := word_of_write hm1 hr3 (o := 0) (n := 4) (by decide) (v := .un .trunc .W32 (.reg c.L.yR))
      (x := y.toNat) (fun j hj ↦ by
        rw [O.mem, findWrite_cons, ite_eq_right (by simp)]; exact findWrite_head hj) (by
        show (UnOp.apply .trunc .W32 (reg st.data c.L.yR)).toNat = _
        rw [trunc32_toNat]; exact B.yR) y.toNat_lt
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have b0 : ∀ n, n ≤ 24 → AgreeAt st.data.dmem st1.data.dmem (linkBucket ctrl i) n := fun n hn ↦ by
    have := hbd 0 n (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have htab : LTab st1.data.dmem c.hdr ctrl (setVal g i (g.val i ++ [y.toNat]))
      (fun k ↦ if k = g.key i then some (g.val i ++ [y.toNat]) else mp k)
      fun j ↦ if j = i then lvh i else lvh j := by
    refine H.tab.setVec hi hf (AgreeAt.of_inRange hhdr) (AgreeAt.of_inRange fun p hp ↦ ?_)
      (b0 4 (by decide)) (fun j hj ↦ hk1 _ (hoB.1 j hj)) ⟨wAgree0 w8 (hbd 8 8 (by decide)) le_rfl, ?_,
        ?_, ?_⟩ (fun j hj ↦ ?_) fun j hj hfj hne ↦ ⟨AgreeAt.of_inRange fun p hp ↦ ?_,
        vec_agree (fun b hb ↦ AgreeAt.of_inRange fun p hp ↦ ?_) (H.tab.hdr j hj hfj).2.2.2⟩
    · rw [ctrl_base ctrl g.mask] at hp
      unfold HashTable.ctrlLen at hp
      exact hd (by omega) (.inr (by omega)) hp
    · rw [show linkBucket ctrl i + 8#64 + 8#64 = linkBucket ctrl i + BitVec.ofNat 64 16 from by
        rw [BitVec.add_assoc]; rfl]
      exact wAgree0 w16 (hbd 16 8 (by decide)) le_rfl
    · rw [show linkBucket ctrl i + 8#64 + 16#64 = linkBucket ctrl i + BitVec.ofNat 64 24 from by
        rw [BitVec.add_assoc]; rfl, List.length_append]
      exact hlenw
    · rw [List.length_append]; exact hroom
    · rw [List.length_append, List.length_singleton] at hj
      by_cases hjl : j < len
      · rw [List.getElem_append_left hjl]
        refine (H.tab.elems i hi hf j hjl).of_agree fun t ht ↦ ?_
        have hq : InRange ((lvh i).ptr + BitVec.ofNat 64 (4 * j)) 4
            ((lvh i).ptr + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 t) := inRange_off0 ht
        have hqV := inRange_part hvn (by omega) hq
        exact hg1 _ (fun h ↦ hVT (h24T _ h) hqV)
          fun h ↦ not_both_off hvn (by omega) (by omega) (.inl (by omega)) hq h
      · obtain rfl : j = len := by omega
        rw [List.getElem_append_right (by omega)]
        simpa [hlen] using hel
    · rw [bucket_base ctrl hj] at hp
      exact hd (by omega) (by omega) hp
    · have hbB : b ∈ gBlocks g lvh := mem_gBlocks.2 ⟨j, hj, hfj, hb⟩
      have hbl0 : b ∈ lb ctrl g lvh := List.mem_append_right _ hbB
      exact hg1 p (fun h ↦ not_inRange_of_apart' hTn (H.blk hbl0).2.1
          (hpw.2.2 _ (List.mem_singleton_self _) b hbB) (h24T p h) hp)
        fun h ↦ not_inRange_of_apart' hvn (H.blk hbl0).2.1
          (gBlocks_apart hpw.2.1 hi hf hj hfj (Ne.symm hne) _ hvb b hb) (hEV p h) hp
  have hlv : (fun j ↦ if j = i then lvh i else lvh j) = lvh := by
    funext j; split
    · rename_i h; rw [h]
    · rfl
  rw [hlv] at htab
  refine .done _ ⟨setVal g i (g.val i ++ [y.toNat]), hstep, H.step hstep (H.toLH.next (ctrl' := ctrl)
    (g' := setVal g i (g.val i ++ [y.toNat])) (lvh' := lvh) G hstep htab H.disj H.emp) fun h0 ↦ ⟨h0, rfl⟩,
    ⟨by rw [O.rsp, lenv_base0]; rfl, ?_, ?_, fun h9 ↦ (O.ks _ (r9_yk h9)).trans (B.r9 h9),
      hm1.df.trans B.df⟩, fun hl ↦ (O.r14 (by rw [hl]; rfl)).trans lenv_base1, hpc1⟩
  · rw [O.ks _ (by simp [Lay.yk])]; exact B.kR
  · rw [O.ks _ (by simp [Lay.yk])]; exact B.yR

/-- **`self.links.entry(x).or_default().push(y)`**: from the probe's first group for `x`, the machine
reaches the copy's end with `y` pushed onto `x`'s links, the links' blocks taken along. -/
theorem push_half (hp : Placed code k) (W : Walks code jt cuts c.L) (G : c.Geo) (A : LAcc E c)
    (hreh : LinksRehashFor E (2 ^ 32) c.S) (hgo : GrowOneL E u32GrowOneLabel 4 4 c.rt c.S)
    (hfit : AnyStop E ∨ (linksOf mp x.toNat).length ≤ 2 ^ 51)
    (st : MachineState) (H : LE E c σ st.data.dmem ctrl g mp lvh) (B : Body c x y r9 st.data)
    (T : TabRegs c ctrl g x st.data) (hpc : st.pc = Host.addrOf (k + c.L.grp))
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 (foldHash32 x)) (hrdx : reg st.data .rdx = 0#64)
    (h2 : H2At (st.data.zmms.get512 .mm0) (HashTable.h2 (foldHash32 x)).toNat)
    (h1 : H2At (st.data.zmms.get512 .mm1) 0xFF) :
    Eventually E.tr (fun st' ↦ (∃ σ' ctrl' g' lvh',
      LStep c σ (lb ctrl g lvh) σ' (lb ctrl' g' lvh') st.data st'.data ∧
      LE E c σ' st'.data.dmem ctrl' g'
        (fun k ↦ if k = x then some (linksOf mp x.toNat ++ [y.toNat]) else mp k) lvh' ∧
      Body c x y r9 st'.data ∧ (c.L.last = false → reg st'.data .r14 = c.a) ∧
      st'.pc = Host.addrOf (k + c.L.fin)) ∨ E.Stp st') st := by
  -- From the push on, for any table reached with `x`'s links so far.
  have fin : ∀ {σ1 : RtState} {ctrl1 : BitVec 64} {g1 : LinkG} {mp1 : UInt32 → Option (List Nat)}
      {lvh1 : Nat → VecHdr} {i1 : Nat} (st1 : MachineState),
      LStep c σ (lb ctrl g lvh) σ1 (lb ctrl1 g1 lvh1) st.data st1.data →
      LE E c σ1 st1.data.dmem ctrl1 g1 mp1 lvh1 → Body c x y r9 st1.data →
      VecRegs c ctrl1 g1 i1 st1.data → g1.key i1 = x → g1.val i1 = linksOf mp x.toNat →
      (∀ k, k ≠ x → mp1 k = mp k) → (g1.val i1).length < (lvh1 i1).cap.toNat →
      st1.pc = Host.addrOf (k + c.L.push) →
      Eventually E.tr (fun st' ↦ (∃ σ' ctrl' g' lvh',
        LStep c σ (lb ctrl g lvh) σ' (lb ctrl' g' lvh') st.data st'.data ∧
        LE E c σ' st'.data.dmem ctrl' g'
          (fun k ↦ if k = x then some (linksOf mp x.toNat ++ [y.toNat]) else mp k) lvh' ∧
        Body c x y r9 st'.data ∧ (c.L.last = false → reg st'.data .r14 = c.a) ∧
        st'.pc = Host.addrOf (k + c.L.fin)) ∨ E.Stp st') st1 := by
    intro σ1 ctrl1 g1 mp1 lvh1 i1 st1 s1 H1 B1 V1 hk hv hoth hroom hpc1
    refine (push_stage hp W G A st1 H1 B1 V1 hroom hpc1).monoR fun st2 ⟨g2, s2, H2, B2, h14, hpc2⟩ ↦ ?_
    refine .inl ⟨σ1, ctrl1, g2, lvh1, s1.trans H.la H.live s2, ?_, B2, h14, hpc2⟩
    have e : (fun k ↦ if k = g1.key i1 then some (g1.val i1 ++ [y.toNat]) else mp1 k) =
        fun k ↦ if k = x then some (linksOf mp x.toNat ++ [y.toNat]) else mp k := by
      funext k
      rw [hk, hv]
      split
      · rfl
      · rename_i h; exact hoth k h
    rwa [e] at H2
  -- From the growth on.
  have grw : ∀ {σ1 : RtState} {ctrl1 : BitVec 64} {g1 : LinkG} {mp1 : UInt32 → Option (List Nat)}
      {lvh1 : Nat → VecHdr} {i1 : Nat} (st1 : MachineState),
      LStep c σ (lb ctrl g lvh) σ1 (lb ctrl1 g1 lvh1) st.data st1.data →
      LE E c σ1 st1.data.dmem ctrl1 g1 mp1 lvh1 → Body c x y r9 st1.data →
      VecRegs c ctrl1 g1 i1 st1.data → g1.key i1 = x → g1.val i1 = linksOf mp x.toNat →
      (∀ k, k ≠ x → mp1 k = mp k) → (lvh1 i1).cap.toNat = (g1.val i1).length →
      st1.pc = Host.addrOf (k + c.L.grow) →
      Eventually E.tr (fun st' ↦ (∃ σ' ctrl' g' lvh',
        LStep c σ (lb ctrl g lvh) σ' (lb ctrl' g' lvh') st.data st'.data ∧
        LE E c σ' st'.data.dmem ctrl' g'
          (fun k ↦ if k = x then some (linksOf mp x.toNat ++ [y.toNat]) else mp k) lvh' ∧
        Body c x y r9 st'.data ∧ (c.L.last = false → reg st'.data .r14 = c.a) ∧
        st'.pc = Host.addrOf (k + c.L.fin)) ∨ E.Stp st') st1 := by
    intro σ1 ctrl1 g1 mp1 lvh1 i1 st1 s1 H1 B1 V1 hk hv hoth hfull hpc1
    refine (grow_stage hp W G A hgo st1 H1 B1 V1 hfull
      (hfit.imp_right fun h ↦ .of_lt (by decide) (by rw [hfull, hv]; exact h)) hpc1).bindR fun st2 h ↦ ?_
    rcases h with ⟨σ2, lvh2, s2, H2, B2, V2, hroom, hpc2⟩ | h
    · exact fin st2 (s1.trans H.la H.live s2) H2 B2 V2 hk hv hoth hroom hpc2
    · exact .done _ (.inr h)
  have s0 : ∀ {st1 : MachineState}, st1.data.dmem = st.data.dmem →
      LStep c σ (lb ctrl g lvh) σ (lb ctrl g lvh) st.data st1.data := fun hd ↦
    (H.keepE G (by rw [hd]; exact fun _ h ↦ h) fun p _ ↦ by rw [hd]).1
  refine (find_stage hp W G A st H B T hpc hrsi hrdx h2 h1).bindR fun st1 ⟨hd1, B1, T1, h⟩ ↦ ?_
  rcases h with ⟨i, hi, hf, hk, hpc1, hbR⟩ | ⟨hx, hpc1⟩
  · -- `x`'s bucket.
    have hv : g.val i = linksOf mp x.toNat := by
      have := H.tab.rep.full i hi hf
      rw [hk] at this
      exact (linksOf_some this).symm
    refine (hit_stage hp W G A st1 (hd1 ▸ H) B1 T1.r14 hi hf hbR hpc1).bindR
      fun st2 ⟨hd2, B2, V2, h⟩ ↦ ?_
    have hd := hd2.trans hd1
    rcases h with ⟨hroom, hpc2⟩ | ⟨hfull, hpc2⟩
    · exact fin st2 (s0 hd) (hd ▸ H) B2 V2 hk hv (fun _ _ ↦ rfl) hroom hpc2
    · exact grw st2 (s0 hd) (hd ▸ H) B2 V2 hk hv (fun _ _ ↦ rfl) hfull hpc2
  · -- `x` absent.
    refine (room_stage hp W G A hreh st1 (hd1 ▸ H) B1 T1 hpc1).bindR fun st2 h ↦ ?_
    rcases h with ⟨σ2, ctrl2, g2, lvh2, s2, H2, hgr, B2, T2, hpc2⟩ | h
    swap
    · exact .done _ (.inr h)
    have s2' := (s0 hd1).trans H.la H.live s2
    refine (insert_stage hp W G A st2 H2 B2 T2 hx hgr hpc2).bindR
      fun st3 ⟨g3, lvh3, i, s3, H3, B3, V3, hk, hfull, hv, hpc3⟩ ↦ ?_
    exact grw st3 (s2'.trans H.la H.live s3) H3 B3 V3 hk (hv.trans (linksOf_none hx).symm)
      (fun k h ↦ ite_eq_right h) hfull hpc3

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Link
