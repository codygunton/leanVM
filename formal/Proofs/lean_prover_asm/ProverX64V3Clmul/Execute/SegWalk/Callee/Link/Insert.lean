module

public import ProverX64V3Clmul.Execute.Links.Insert
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Link.Find

/-!
# `link` under a run (x86-64): an empty `Vec` inserted

`insert_stage`: from the insert slot's search with room for an entry, the key `x` absent, the machine finds the slot (`slot_spec`), writes its control byte (`put`)
and its mirror, the entry `(x, vec![])` and the header's `growth_left` and `items` (`mir`), and reaches the growth of `x`'s `Vec`: the table holds `x` with no links
(`LTab.insert`), its `Vec` of capacity zero.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Link

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (foldHash32)
open ProverX64V3Clmul.Execute.Links
open ProverX64V3Clmul.Execute.SegRun (linkBucket)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange vec_agree poolBytes not_both_off)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Pool.Fixups (load_eval and_mask_mod)

public section

variable [Host] {E : RunCfg} {c : LCtx} {x y : UInt32} {r9 ctrl : BitVec 64} {g : LinkG}
  {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {σ : RtState}
  {mp : UInt32 → Option (List Nat)} {lvh : Nat → VecHdr}

/-- **The insert's writes run** (`put`, `mir`), from the slot found. -/
theorem write_stage (hp : Placed code k) (W : Walks code jt cuts c.L) (G : c.Geo) (A : LAcc E c)
    (st : MachineState) (H : LE E c σ st.data.dmem ctrl g mp lvh) (B : Body c x y r9 st.data)
    (h14 : reg st.data .r14 = c.a) (hrax : reg st.data .rax = ctrl)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 g.mask)
    (htR : (reg st.data c.L.tR).toNat % 256 = (HashTable.h2 (foldHash32 x)).toNat)
    (hroom : 0 < g.growth) {I : Nat} (hs : g.findInsertSlot (foldHash32 x) = some I)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 I)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 (g.ctrl I).toNat)
    (hpc : st.pc = Host.addrOf (k + c.L.put)) :
    Eventually E.tr (fun st' ↦ Wrote c ctrl g x I st.data.dmem st'.data.dmem ∧
      Body c x y r9 st'.data ∧ (c.L.last = false → reg st'.data .r14 = c.a) ∧
      reg st'.data c.L.bR = ctrl - BitVec.ofNat 64 (32 * I) ∧ reg st'.data c.L.iR = 0#64 ∧
      st'.pc = Host.addrOf (k + c.L.grow)) st := by
  obtain ⟨hI, hnf, -⟩ := H.tab.rep.findInsertSlot_spec hs
  have hsh := H.tab.rep.shape
  have hm0 : g.mask ≠ 0 := fun h0 ↦ by have := (H.tab.rep.empty h0).2.1; omega
  have hT := LH.mem_tblk (ctrl := ctrl) (lvh := lvh) hm0
  have hTn := (H.blk hT).2.1
  have hoT := H.off_blk G hT
  obtain ⟨hM1, hM2⟩ := mirror_le g I
  set M := HashTable.RawTable.mirrorPos g.mask I with hMd
  have hb256 : (HashTable.h2 (foldHash32 x)).toNat < 256 := UInt8.toNat_lt _
  have hbyte : Sym.byteOf (UnOp.apply .trunc .W8 (reg st.data c.L.tR)) 0 =
      HashTable.h2 (foldHash32 x) := by
    rw [byteOf_trunc8, htR, UInt8.ofNat_toNat]
  -- The slot's byte.
  have hcI := ctrl_off ctrl g.mask I
  have hoI : Off c.F c.a c.L.sz st.data.dmem (ctrl + BitVec.ofNat 64 I) 1 := by
    rw [hcI]; exact hoT.sub (by simp only [tblk]; omega) (by decide)
  let env1 := lenv c.F c.a c.L.sz st.data [(ctrl + BitVec.ofNat 64 I, 1)] []
  have hwf1 : env1.WFRo := lenv_wf (H.base G) (by simpa using hoI) fun i hi _ j hj hne ↦ by
    simp at hi hj; omega
  have hin1 : OIn E env1 := lenv_in (A.frame G) A.self (.own fun i hi ↦ by
    rw [hcI]; exact H.has_part A hT (n := 1) (by simp only [tblk]; omega) hi)
  have hb1 : env1.base 2 = ctrl + BitVec.ofNat 64 I := lenv_base (r := 0) rfl
  have hr1 : env1.regions[2]? = some (ctrl + BitVec.ofNat 64 I, 1) := rfl
  have hmt1 : Match env1 c.L.putS st.data := by
    refine match_body (rs := [(ctrl + BitVec.ofNat 64 I, 1)]) (noSelf := false) ⟨rfl, trivial⟩ B.rsp
      (fun _ ↦ h14) trivial ⟨?_, trivial⟩ trivial trivial
    dsimp only
    rw [eval_mkAdd64, ofInt0, hb1]
    change reg st.data .rax + reg st.data .rdx = _
    rw [hrax, hrdx]
  refine walk_acc A.ok hp W.put hwf1 hin1 (by simp [Lay.putE, AllOf, Stop.RetOk]) hpc hmt1
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf1
  have hg1 : ∀ p, p ≠ ctrl + BitVec.ofNat 64 I → st1.data.dmem.get? p = st.data.dmem.get? p := by
    intro p hpI
    refine hm1.get?_mem0_ro hwf1 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [O.mem, List.mem_singleton] at hw
    subst hw
    rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    dsimp only at h1 h2
    exact hpI (BitVec.eq_of_toNat_eq (by omega))
  have hgI : st1.data.dmem.get? (ctrl + BitVec.ofNat 64 I) = some (HashTable.h2 (foldHash32 x)) := by
    have := hm1.mem 2 _ 1 hr1 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    unfold memByte
    rw [O.mem]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st.data c.L.tR)) 0) = _
    rw [hbyte]
  have h141 : reg st1.data .r14 = c.a := (O.r14 rfl).trans lenv_base1
  have hrsp1 : rspOf st1.data = c.F + 8#64 := by rw [O.rsp, lenv_base0]; rfl
  have hsk1 : ∀ r ∈ .rsi :: .rdx :: c.L.sk, reg st1.data r = reg st.data r := O.ks
  have hrdi1 : reg st1.data .rdi = BitVec.ofNat 64 (M - 16) := by
    rw [O.rv (.rdi, _) List.mem_cons_self]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    change (reg st.data .rdx + BitVec.ofNat 64 18446744073709551600) &&& reg st.data .rcx = _
    rw [hrdx, hrcx]
    exact mirror_eval hsh H.maskLt I
  -- The mirror, the bucket, the pool.
  have hcM := ctrl_off ctrl g.mask M
  have hbI : linkBucket ctrl I = _ := bucket_base ctrl hI
  have hoM : Off c.F c.a c.L.sz st1.data.dmem (ctrl + BitVec.ofNat 64 M) 1 := by
    rw [hcM]; exact (hoT.sub (by simp only [tblk]; omega) (by decide)).kept hk1
  have hoB : Off c.F c.a c.L.sz st1.data.dmem (linkBucket ctrl I) 32 :=
    (H.off_bucket G hm0 hI).kept hk1
  have hoP : Off c.F c.a c.L.sz st1.data.dmem (addrOf c.L.pool) 16 := (off_pool H.toLH G).kept hk1
  have hPT : Apart (addrOf c.L.pool) 16 (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 :=
    H.apart_blk hT hoP.2.1 (by decide) fun q hq ↦ .inr (.inr (.inl hq))
  let rs2 : List (BitVec 64 × Nat) :=
    [(ctrl + BitVec.ofNat 64 M, 1), (linkBucket ctrl I, 32), (addrOf c.L.pool, 16)]
  let env2 := lenv c.F c.a c.L.sz st1.data rs2 [4]
  have aMB : Apart (ctrl + BitVec.ofNat 64 M) 1 (linkBucket ctrl I) 32 := by
    rw [hcM, hbI]
    exact apart_offs hTn (by simp only [tblk]; omega) (by simp only [tblk]; omega) (by decide)
      (by decide) (.inr (by omega))
  have aPM : Apart (addrOf c.L.pool) 16 (ctrl + BitVec.ofNat 64 M) 1 := by
    rw [hcM]; exact apart_sub hPT hTn (by simp only [tblk]; omega) (by decide)
  have aPB : Apart (addrOf c.L.pool) 16 (linkBucket ctrl I) 32 := by
    rw [hbI]; exact apart_sub hPT hTn (by simp only [tblk]; omega) (by decide)
  have hwf2 : env2.WFRo := by
    refine lenv_wf ((H.base G).kept hk1) (fun e he ↦ ?_) fun i hi hro j hj hne ↦ ?_
    · simp only [rs2, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hoM
      · exact hoB
      · exact hoP
    · have hi3 : i < 3 := hi
      have hj3 : j < 3 := hj
      have hi2 : i ≠ 2 := fun e ↦ hro (by rw [e]; exact List.mem_singleton_self _)
      interval_cases i <;> interval_cases j
      · exact absurd rfl hne
      · exact aMB
      · exact apart_symm aPM
      · exact apart_symm aMB
      · exact absurd rfl hne
      · exact apart_symm aPB
      all_goals exact absurd rfl hi2
  have hs1 : LStep c σ (lb ctrl g lvh) σ (lb ctrl g lvh) st.data st1.data := H.writes G hk1
    (fun p hp ↦ hg1 p fun e ↦ hp (.inr ⟨_, hT, by
      rw [e, hcI]; exact inRange_part hTn (o := 32 * (g.mask + 1) + I) (k := 1) (by simp only [tblk]; omega) (by
        unfold InRange; rw [BitVec.sub_self]; decide)⟩)) fun _ ↦ .rfl
  have acc : ∀ {o n i : Nat}, o + n ≤ (tblk ctrl g.mask).2 → i < n →
      E.Rd st1.data.dmem ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        E.Wr st1.data.dmem ((tblk ctrl g.mask).1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho hi ↦
    H.thaw.acc A hs1 hT (inRange_part hTn ho (inRange_off0 hi))
  have hin2 : OIn E env2 := lenv_in (A.frame G) A.self fun r b n h i hi ↦ by
    match r, h with
    | 0, h =>
      cases h
      rw [hcM]
      exact (acc (o := 32 * (g.mask + 1) + M) (n := 1) (by simp only [tblk]; omega) hi).imp_right fun h _ ↦ h
    | 1, h =>
      cases h
      rw [hbI]
      exact (acc (o := 32 * (g.mask + 1) - 32 * (I + 1)) (n := 32) (by simp only [tblk]; omega) hi).imp_right fun h _ ↦ h
    | 2, h =>
      cases h
      exact ⟨A.pool _ _ (inRange_off0 hi), fun h ↦ absurd (List.mem_singleton_self _) h⟩
    | r + 3, h => simp [rs2] at h
  have hb22 : env2.base 2 = ctrl + BitVec.ofNat 64 M := lenv_base (r := 0) rfl
  have hb23 : env2.base 3 = linkBucket ctrl I := lenv_base (r := 1) rfl
  have hb24 : env2.base 4 = addrOf c.L.pool := lenv_base (r := 2) rfl
  have hrax1 : reg st1.data .rax = ctrl := (hsk1 _ (by simp [Lay.sk])).trans hrax
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 I := (hsk1 _ (by simp)).trans hrdx
  have hoff5 : Lay.off5.eval env2 = BitVec.ofNat 64 (32 * I) := by
    show BinOp.apply .shl .W64 (reg st1.data .rdx) (BitVec.ofNat 64 5) = _
    rw [hrdx1, eval_shl5]
  have hmt2 : Match env2 c.L.mirS st1.data := by
    refine match_body (rs := rs2) (noSelf := false) ⟨rfl, rfl, rfl, trivial⟩ hrsp1 (fun _ ↦ h141)
      trivial ⟨?_, ?_, ?_, trivial⟩ (bounds_align hb24 (G.pool _ (.inl rfl)).2.1) ⟨hb24, trivial⟩
    · dsimp only
      rw [eval_mkAdd64, hb22]
      change reg st1.data .rax + reg st1.data .rdi = _
      rw [hrax1, hrdi1, show BitVec.ofInt 64 (-16) = - BitVec.ofNat 64 16 from by decide,
        show BitVec.ofNat 64 M = BitVec.ofNat 64 (M - 16) + BitVec.ofNat 64 16 from by
          rw [← BitVec.ofNat_add, Nat.sub_add_cancel hM1]]
      ring
    · dsimp only
      rw [eval_mkBin, hoff5, hb23, ← bucket_alias]
      change BinOp.apply .sub .W64 (reg st1.data .rax) _ = _
      rw [hrax1]
      simp only [BinOp.apply, low_W64, ext_W64]
    · dsimp only
      rw [eval_mkAdd64, eval_mkUn, hoff5, hb23, ← bucket_alias]
      change reg st1.data .rax + UnOp.apply .neg .W64 _ = _
      rw [hrax1]
      simp only [UnOp.apply, low_W64, ext_W64]
      ring
  refine walk_acc A.ok hp W.mir hwf2 hin2 (by simp [Lay.mirE, AllOf, Stop.RetOk]) hpc1 hmt2
    ⟨fun S hS st2 hm2 _ hpc2 ↦ ?_, trivial⟩
  have O2 := OkAt.of hm2 hS
  have hsz := G.hdrIn
  have hr21 : env2.regions[1]? = some (c.a, c.L.sz) := rfl
  have hr22 : env2.regions[2]? = some (ctrl + BitVec.ofNat 64 M, 1) := rfl
  have hr23 : env2.regions[3]? = some (linkBucket ctrl I, 32) := rfl
  have eh : ∀ o, c.hdr + BitVec.ofNat 64 o = c.a + BitVec.ofNat 64 (c.L.o + o) := fun o ↦ by
    rw [LCtx.hdr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hg2 : ∀ p, ¬ InRange (c.hdr + 16#64) 16 p → ¬ InRange (linkBucket ctrl I) 32 p →
      p ≠ ctrl + BitVec.ofNat 64 M → st2.data.dmem.get? p = st1.data.dmem.get? p := by
    intro p n1 n2 n3
    have n1' : ¬ InRange (c.a + BitVec.ofNat 64 (c.L.o + 16)) 16 p := by rw [← eh]; exact n1
    refine hm2.get?_mem0_ro hwf2 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [O2.mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hB : ∀ o n, o + n ≤ 32 → (linkBucket ctrl I).toNat + o ≤ p.toNat →
        p.toNat < (linkBucket ctrl I).toNat + o + n → False := fun o n h h1 h2 ↦
      n2 (by
        have := inRange_add (b := linkBucket ctrl I) (p := p) (o := 0) (n := 32) (by omega) (by omega)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hr21, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact n1' (inRange_add (by dsimp only at h1; omega) (by dsimp only at h2; omega))
    · rw [hr21, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact n1' (inRange_add (by dsimp only at h1; omega) (by dsimp only at h2; omega))
    · rw [hr23, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact hB _ _ (Nat.le_of_ble_eq_true rfl) h1 h2
    · rw [hr23, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact hB _ _ (Nat.le_of_ble_eq_true rfl) h1 h2
    · rw [hr23, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact hB _ _ (Nat.le_of_ble_eq_true rfl) h1 h2
    · rw [hr23, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact hB _ _ (Nat.le_of_ble_eq_true rfl) h1 h2
    · rw [hr22, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      dsimp only at h1 h2
      exact n3 (BitVec.eq_of_toNat_eq (by omega))
  have hsc1 : ∀ r ∈ c.L.sk, reg st1.data r = reg st.data r := fun r hr ↦ hsk1 r (by simp [hr])
  have hkR1 : reg st1.data c.L.kR = reg st.data c.L.kR := hsc1 _ (by simp [Lay.sk])
  have hyR1 : reg st1.data c.L.yR = reg st.data c.L.yR := hsc1 _ (by simp [Lay.sk])
  have htR1 : reg st1.data c.L.tR = reg st.data c.L.tR := hsc1 _ (by simp [Lay.sk])
  -- The control bytes.
  have hvM : st2.data.dmem.get? (ctrl + BitVec.ofNat 64 M) = some (HashTable.h2 (foldHash32 x)) := by
    have := hm2.mem 2 _ 1 hr22 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    unfold memByte
    rw [O2.mem]
    show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st1.data c.L.tR)) 0) = _
    rw [htR1, hbyte]
  have hInr : InRange ((tblk ctrl g.mask).1 + BitVec.ofNat 64 (32 * (g.mask + 1) + I)) 1
      (ctrl + BitVec.ofNat 64 I) := by
    rw [← hcI]; unfold InRange; rw [BitVec.sub_self]; decide
  have hInT : InRange (tblk ctrl g.mask).1 (tblk ctrl g.mask).2 (ctrl + BitVec.ofNat 64 I) :=
    inRange_part hTn (by simp only [tblk]; omega) hInr
  have hhn : NoWrap c.hdr 32 := by
    have h1 := G.selfNw
    unfold NoWrap at h1 ⊢
    rw [LCtx.hdr, toNat_add_of_lt (by omega)]; omega
  have hhp : ∀ {p}, InRange (c.hdr + 16#64) 16 p → InRange c.hdr 32 p := fun h ↦
    inRange_part (o := 16) hhn (by decide) h
  have hnh : ∀ {p}, InRange c.hdr 32 p → p ≠ ctrl + BitVec.ofNat 64 I := fun h e ↦
    (H.off _ (G.wr (.inr h))).2.2 ⟨_, hT, e ▸ hInT⟩
  have hvI : st2.data.dmem.get? (ctrl + BitVec.ofNat 64 I) = some (HashTable.h2 (foldHash32 x)) := by
    by_cases hIM : ctrl + BitVec.ofNat 64 I = ctrl + BitVec.ofNat 64 M
    · rw [hIM]; exact hvM
    · rw [hg2 _ (fun h ↦ hnh (hhp h) rfl) (fun h ↦ ?_) hIM]; exact hgI
      rw [hbI] at h
      exact not_both_off hTn (by simp only [tblk]; omega) (by simp only [tblk]; omega)
        (.inr (by omega)) hInr h
  -- The header's words before.
  have hw1 : ∀ o v, o + 8 ≤ 32 → WordAt st.data.dmem (c.hdr + BitVec.ofNat 64 o) 8 v →
      (Sym.load 1 (c.L.o + o) 8).eval env2 = BitVec.ofNat 64 v := fun o v ho hw ↦ by
    refine load_eval ?_
    rw [show env2.base 1 = c.a from lenv_base1, ← eh]
    exact hw.of_agree fun i hi ↦ hg1 _ (hnh (inRange_part hhn (by omega) (inRange_off0 hi)))
  have hgl := hw1 16 _ (by decide) H.tab.tab.growth
  have hit := hw1 24 _ (by decide) H.tab.tab.items
  have hpw : (Sym.load 4 8 8).eval env2 = BitVec.ofNat 64 18446744073709551615 := by
    refine load_eval ?_
    rw [hb24]
    refine (pool_word H.pool).of_agree fun i hi ↦ hg1 _ fun e ↦ ?_
    have hP : InRange (addrOf c.L.pool) 16 (addrOf c.L.pool + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) :=
      inRange_part hoP.2.1 (o := 8) (k := 8) (by decide) (inRange_off0 hi)
    exact not_inRange_of_apart' hoP.2.1 hTn hPT hP (e ▸ hInT)
  have hlow : lowBit.eval env2 = if g.ctrl I = HashTable.ctrlEmpty then 1#64 else 0#64 := by
    refine eval_lowBit (env := env2) ((hsk1 _ (by simp)).trans hrsi) ?_
    rcases hsh.ctrlOk I hI with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd h hnf
  have hgr := H.growthLt
  have hcap : g.items + 1 < 2 ^ 64 := by
    have h1 := H.tab.rep.growth
    have h2 := HashTable.RawTable.capOf_lt g.mask
    have h3 := H.maskLt
    omega
  refine .done _ ⟨⟨fun p hp' ↦ hm2.kept_ro hwf2 p (hk1 p hp'), fun p h1 h2 h3 h4 ↦
      (hg2 p h1 h2 h4).trans (hg1 p h3), hvI, hvM, ?_, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _⟩,
    ⟨by rw [O2.rsp, lenv_base0]; rfl, ?_, ?_, fun h9 ↦ ?_, hm2.df.trans (hm1.df.trans B.df)⟩,
    fun hl ↦ (O2.r14 (by rw [hl]; rfl)).trans lenv_base1, ?_, O2.rv (c.L.iR, .lit 0) (by simp), hpc2⟩
  · -- `growth_left`
    rw [show c.hdr + 16#64 = _ from eh 16]
    refine word_of_write hm2 hr21 (by omega) (v := .bin .sub .W64 (.load 1 (c.L.o + 16) 8) lowBit)
      (fun i hi ↦ ?_) ?_ ?_
    · rw [O2.mem, findWrite_cons, ite_eq_right (by dsimp only; omega)]
      exact findWrite_head hi
    · show (BinOp.apply .sub .W64 _ _).toNat = _
      rw [hgl, hlow]
      simp only [BinOp.apply, low_W64, ext_W64]
      split
      · rw [show BitVec.ofNat 64 g.growth - 1#64 = BitVec.ofNat 64 (g.growth - 1) from by
          obtain ⟨n, hn⟩ : ∃ n, g.growth = n + 1 := ⟨g.growth - 1, by omega⟩
          rw [hn, BitVec.ofNat_add, Nat.add_sub_cancel, BitVec.add_sub_cancel],
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · rw [BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgr]
    · show _ < 2 ^ 64
      split <;> omega
  · -- `items`
    rw [show c.hdr + 24#64 = _ from eh 24]
    refine word_of_write hm2 hr21 (by omega)
      (v := .bin .sub .W64 (.load 1 (c.L.o + 24) 8) (.load 4 8 8)) (fun i hi ↦ ?_) ?_ hcap
    · rw [O2.mem]; exact findWrite_head hi
    · show (BinOp.apply .sub .W64 _ _).toNat = _
      rw [hit, hpw]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show BitVec.ofNat 64 g.items - BitVec.ofNat 64 18446744073709551615 =
        BitVec.ofNat 64 (g.items + 1) from by
          rw [BitVec.ofNat_add, sub_eq_add_neg]; congr 1,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  · -- The key.
    have := word_of_write hm2 hr23 (o := 0) (n := 4) (by decide) (v := .un .trunc .W32 (.reg c.L.kR))
      (x := x.toNat) (fun i hi ↦ by
        rw [O2.mem]
        rw [findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp),
          findWrite_cons,
          ite_eq_right (by dsimp only; omega), findWrite_cons, ite_eq_right (by dsimp only; omega),
          findWrite_cons, ite_eq_right (by dsimp only; omega)]
        exact findWrite_head hi) (by
        show (UnOp.apply .trunc .W32 (reg st1.data c.L.kR)).toNat = _
        rw [trunc32_toNat, hkR1]; exact B.kR) x.toNat_lt
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · -- The `Vec`'s capacity.
    refine word_of_write hm2 hr23 (o := 8) (n := 8) (by decide) (v := .lit 0) (fun i hi ↦ ?_) rfl
      (by decide)
    rw [O2.mem]
    rw [findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp),
          findWrite_cons,
      ite_eq_right (by dsimp only; omega), findWrite_cons, ite_eq_right (by dsimp only; omega)]
    exact findWrite_head hi
  · -- Its pointer.
    rw [show linkBucket ctrl I + 8#64 + 8#64 = linkBucket ctrl I + BitVec.ofNat 64 16 from by
      rw [BitVec.add_assoc]; rfl]
    refine word_of_write hm2 hr23 (o := 16) (n := 8) (by decide) (v := .lit 4) (fun i hi ↦ ?_) rfl
      (by decide)
    rw [O2.mem]
    rw [findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp),
          findWrite_cons,
      ite_eq_right (by dsimp only; omega)]
    exact findWrite_head hi
  · -- Its length.
    rw [show linkBucket ctrl I + 8#64 + 16#64 = linkBucket ctrl I + BitVec.ofNat 64 24 from by
      rw [BitVec.add_assoc]; rfl]
    refine word_of_write hm2 hr23 (o := 24) (n := 8) (by decide) (v := .lit 0) (fun i hi ↦ ?_) rfl
      (by decide)
    rw [O2.mem]
    rw [findWrite_cons, ite_eq_right (by simp), findWrite_cons, ite_eq_right (by simp)]
    exact findWrite_head hi
  · rw [O2.ks _ (by simp [Lay.yk])]
    show (reg st1.data c.L.kR).toNat % _ = _
    rw [hkR1]; exact B.kR
  · rw [O2.ks _ (by simp [Lay.yk])]
    show (reg st1.data c.L.yR).toNat % _ = _
    rw [hyR1]; exact B.yR
  · rw [O2.ks _ (r9_yk h9)]
    exact (hsc1 _ (r9_sk h9)).trans (B.r9 h9)
  · rw [O2.rv (c.L.bR, .bin .sub .W64 (.reg .rax) Lay.off5) List.mem_cons_self]
    show BinOp.apply .sub .W64 (reg st1.data .rax) (Lay.off5.eval env2) = _
    rw [hoff5, hrax1]
    simp only [BinOp.apply, low_W64, ext_W64]

/-- **An empty `Vec` inserted for `x`.** -/
theorem insert_stage (hp : Placed code k) (W : Walks code jt cuts c.L) (G : c.Geo) (A : LAcc E c)
    (st : MachineState) (H : LE E c σ st.data.dmem ctrl g mp lvh) (B : Body c x y r9 st.data)
    (T : TabRegs c ctrl g x st.data) (hx : mp x = none) (hroom : 0 < g.growth)
    (hpc : st.pc = Host.addrOf (k + c.L.slot)) :
    Eventually E.tr (fun st' ↦ ∃ (g' : LinkG) (lvh' : Nat → VecHdr) (i : Nat),
      LStep c σ (lb ctrl g lvh) σ (lb ctrl g' lvh') st.data st'.data ∧
      LE E c σ st'.data.dmem ctrl g' (fun k' ↦ if k' = x then some [] else mp k') lvh' ∧
      Body c x y r9 st'.data ∧ VecRegs c ctrl g' i st'.data ∧ g'.key i = x ∧
      (lvh' i).cap.toNat = (g'.val i).length ∧ g'.val i = [] ∧
      st'.pc = Host.addrOf (k + c.L.grow)) st := by
  have hlt : foldHash32 x < 2 ^ 64 := ProverAsm.Model.Segments.RawTable.foldHash_lt _
  obtain ⟨I, hI⟩ := H.tab.rep.findInsertSlot_isSome (foldHash32 x)
  obtain ⟨hIm, hnf, -⟩ := H.tab.rep.findInsertSlot_spec hI
  refine (slot_spec hp W st (H.toLH.slotAt G B.rsp T.r14 T.rax T.rcx) (H.pacc A G).toGAcc hpc hlt T.hR hI).bindR
    fun st1 ⟨hpc1, hs1, hrdx, hrsi⟩ ↦ ?_
  have hd := hs1.mem
  have B1 : Body c x y r9 st1.data := B.of_same hs1 (by simp [Lay.sk]) (by simp [Lay.sk]) r9_sk
  refine (write_stage hp W G A st1 (hd ▸ H) B1 (hs1.r14.trans T.r14)
    ((hs1.ks _ (by simp [Lay.sk])).trans T.rax) ((hs1.ks _ (by simp [Lay.sk])).trans T.rcx)
    (by rw [hs1.ks _ (by simp [Lay.sk])]; exact T.tR) hroom hI hrdx hrsi hpc1).monoR
    fun st2 ⟨hw, B2, h14, hbR, hiR, hpc2⟩ ↦ ?_
  rw [hd] at hw
  obtain ⟨hstep, H2⟩ := hw.held (m := st.data) H.toLH G hx hroom hI
  have ev : (g.setSlot I x [] (HashTable.h2 (foldHash32 x))).val I = [] := ite_eq_left rfl
  refine ⟨_, _, I, hstep, H.step hstep H2 fun h0 ↦ ⟨h0, rfl⟩, B2, ⟨hIm, (setSlot_full H.tab.rep.shape hIm hIm _ _
    (HashTable.RawTable.h2_lt hlt)).2 (.inl rfl), h14, hbR, ?_⟩, ite_eq_left rfl, ?_, ev, hpc2⟩
  · rw [ev]; exact hiR
  · rw [ev, ite_eq_left rfl]; rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Link
