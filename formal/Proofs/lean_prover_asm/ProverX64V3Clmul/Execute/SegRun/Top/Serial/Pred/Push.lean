module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Grow
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Ends
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks2

/-!
# `segments::run`'s serial part (x86-64): the argument pushed in `predict`

From 975 (`ag`) and 985 (`agG`) to the push (677, `ap`), whose entry is a window of the arguments' block, and from there
to the next offset (704) or the loop's end (989) with one argument more (`ap_step`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor)
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun (CellAt stateCode)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Trace (add_apply)
open ProverX64V3Clmul.Hints (inRange_off inRange_off0 inRange_sub)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)
open LeanVM.Parameters (K)

@[expose] public section

/-- The push's writes: the length's two words and the entry. -/
def limP0 : List (Nat × Nat × Nat) := [(0, 248, 256), (0, 1048, 1056)]
def limP : List (Nat × Nat × Nat) := limP0 ++ [(13, 0, 48)]

/-- **The push's edge's check.** -/
def pushOk (B : Cut2) (S : SState) : Bool :=
  edgeOk2 (sg ap B S) ap B 13 S limP && (ap.dirty ++ limP0).all (covered (sg ap B S) [] ap B) &&
    (loopGh.all fun j ↦ j == 152 || decide (sv (sg ap B S) j = .var j)) &&
    decide (sv (sg ap B S) 152 = .bin .add .W64 (.var 152) (.lit 1))

/-- The state byte's term as the push stores it. -/
def stT : Sym := .un .trunc .W8 (.un .trunc .W32 (.bin .add .W64 (.un (.bytes 0 1) .W64 (.var 186))
  (.bin .shl .W64 (.bin .add .W64 (.load 0 297 1) (.bin .shl .W64 (.bin .add .W64 (.load 0 298 1)
    (.bin .shl .W64 (.load 0 299 1) (.lit 8))) (.lit 8))) (.lit 8))))

end

public section

theorem ap_ok : edOk ag' ap wAg.S0 = true ∧ edOk agG ap wAgG.S0 = true ∧ sv (sg ag' ap wAg.S0) 179 = argE ∧
    sv (sg agG ap wAgG.S0) 179 = argE ∧ (∀ j ∈ argGh, sv (sg ag' ap wAg.S0) j = .var j) ∧
    (∀ j ∈ argGh, sv (sg agG ap wAgG.S0) j = .var j) := by
  decide +kernel

theorem push_ok : pushOk pl wAp.S0 = true ∧ pushOk pe wAp.S0 = true ∧ nextSg (sg ap pl wAp.S0) = true := by
  decide +kernel

/-- The entry's words. -/
theorem push_mem : (∀ i < 8, findWrite 13 (0 + i) wAp.S0.mem = some (.var 184, i)) ∧
    (∀ i < 8, findWrite 13 (8 + i) wAp.S0.mem = some (.var 185, i)) ∧
    (∀ i < 8, findWrite 13 (16 + i) wAp.S0.mem = some (.var 183, i)) ∧
    (∀ i < 4, findWrite 13 (24 + i) wAp.S0.mem = some (.un .trunc .W32 (.var 170), i)) ∧
    (∀ i < 1, findWrite 13 (28 + i) wAp.S0.mem = some (stT, i)) ∧
    (∀ i < 4, findWrite 13 (32 + i) wAp.S0.mem = some (.un .trunc .W32 (.var 156), i)) ∧
    ∀ i < 8, findWrite 13 (40 + i) wAp.S0.mem = some (.var 177, i) := by
  decide +kernel

/-! ## The terms -/

theorem mod256_b8 (x : BitVec 64) : x.toNat % 256 = (b8 x).toNat := (BitVec.toNat_setWidth 8 x).symm

theorem b8_add64 (x y : BitVec 64) : b8 (BinOp.apply .add .W64 x y) = b8 x + b8 y := by
  rw [add_apply]
  unfold b8
  exact BitVec.setWidth_add x y (by decide)

theorem b8_shl8 (x : BitVec 64) : b8 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 8)) = 0 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  show BitVec.setWidth 8 (x <<< 8) = 0
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  show _ = 0
  omega

theorem b8_trunc8 (x : BitVec 64) : b8 (UnOp.apply .trunc .W8 x) = b8 x := b8_ext _

/-- The state byte is `Written`. -/
theorem stT_eval [Host] {E : Env} (h : b8 (E.vars 186) = 2) : (stT.eval E).toNat % 256 = 2 := by
  rw [mod256_b8]
  have e : b8 ((Sym.un (.bytes 0 1) .W64 (.var 186)).eval E) = 2 := by
    rw [← h]
    show b8 (BitVec.ofNat 64 ((E.vars 186).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 1))) = _
    apply BitVec.eq_of_toNat_eq
    rw [← mod256_b8, ← mod256_b8, BitVec.toNat_ofNat]
    omega
  simp only [stT, Sym.eval] at e ⊢
  rw [b8_trunc8, b8_trunc, b8_add64, b8_shl8, e]
  rfl

theorem trunc32_mod {n : Nat} : (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)).toNat % 256 ^ 4 = n % 2 ^ 32 := by
  show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n))).toNat % _ = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The entry's place: `48 len` past the block. -/
theorem argE_eval [Host] {E : Env} {n : Nat} (h : E.vars 152 = BitVec.ofNat 64 n) :
    argE.eval E = E.vars 151 + BitVec.ofNat 64 (48 * n) := by
  have key : ∀ x : BitVec 64, BinOp.apply .shl .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 4) = x * BitVec.ofNat 64 48 := fun x ↦ by
    simp only [BinOp.apply, low_W64, ext_W64]
    show (x + x * BitVec.ofNat 64 2) <<< 4 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  show BinOp.apply .add .W64 (E.vars 151) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.vars 152)
    (BinOp.apply .mul .W64 (E.vars 152) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
  rw [key, add_apply, h]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [← Nat.mul_mod, Nat.mul_comm]

theorem inLim_append [Host] {E : Env} {l l' : List (Nat × Nat × Nat)} {p : BitVec 64} (h : InLim E (l ++ l') p) :
    InLim E l p ∨ InLim E l' p := by
  obtain ⟨q, hq, h⟩ := h
  exact (List.mem_append.mp hq).imp (fun hq ↦ ⟨q, hq, h⟩) fun hq ↦ ⟨q, hq, h⟩

section
variable [Host] {c : Ctx} {X : PredX} {A B : Cut2} {o : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
  {st st' : MachineState} {S : SState} {k2 : Cell} {r : K}

omit [Host] in
/-- The arguments' block. -/
theorem args_block {g : Nat → BitVec 64} {a : List Arg} (hlt : a.length < (g 150).toNat) :
    (⟨g 150, g 151⟩ : VecHdr).block 48 = [(g 151, 48 * (g 150).toNat)] :=
  vec_mem (v := ⟨g 150, g 151⟩) hlt (Nat.le_refl _)

/-- **To the push** (677). -/
theorem to_ap (hpre : EntryPre c) (hL : Layout c) (h : AtP c X A o a σ g st) (hA : ArgG k2 r g)
    (hlt : a.length < (g 150).toNat) (hra : A.rs = baseRs) (hm : Match (A.envAt c.k g st.data) S st'.data)
    (hd : edOk A ap S = true) (h179 : sv (sg A ap S) 179 = argE) (hgs : ∀ j ∈ argGh, sv (sg A ap S) j = .var j)
    (hpc : st'.pc = Host.addrOf (c.k + 677)) : ∃ g', AtP c X ap o a σ g' st' ∧ ArgG k2 r g' ∧
      a.length < (g' 150).toNat := by
  have hg : ∀ j ∈ loopGh, gOf (sg A ap S) (A.envAt c.k g st.data) j = g j := edOk_3 hd
  have ev : ∀ j ∈ argGh, gOf (sg A ap S) (A.envAt c.k g st.data) j = g j := fun j hj ↦ by
    show (sv _ _).eval _ = _
    rw [hgs j hj]
    rfl
  have e179 : gOf (sg A ap S) (A.envAt c.k g st.data) 179 = g 151 + BitVec.ofNat 64 (48 * a.length) := by
    show (sv _ _).eval _ = _
    rw [h179]
    exact argE_eval (E := A.envAt c.k g st.data) h.loop.aLen
  have hg' : BaseG c X.it (gOf (sg A ap S) (A.envAt c.k g st.data)) := h.held.baseG.of_gOf sg_low fun _ ↦ rfl
  refine ⟨_, (h.to hpre hL (B := ap) (ra := []) (by rw [hra, List.append_nil]) hm hd hpc h.loop.oLt
    ((ev 156 (by decide)).trans h.loop.g156) ((ev 157 (by decide)).trans h.loop.g157) h.loop.args
    (rest := [(179, 48)]) rfl rfl (fun i hi ↦ ?_) (.inl (Nat.le_refl _)) (fun q hq ↦ ?_) fun q hq ↦ ?_).1,
    hA.congr ev, ?_⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    decide
  · rw [List.mem_singleton] at hq
    subst hq
    dsimp only
    rw [e179]
    exact h.held.core.win hL (N := 48 * (g 150).toNat) (List.mem_append_right _ (by
      rw [own_split, args_block hlt]; simp)) (by decide) (by omega)
  · have hq' : q ∈ [(argE, 13, (0 : Int))] := hq
    rw [List.mem_singleton] at hq'
    subst hq'
    dsimp only
    rw [base_13 hg' (A := ap) (r := []) rfl, e179]
    refine (argE_eval (n := a.length) ((hg 152 (by decide)).trans h.loop.aLen)).trans ?_
    show gOf (sg A ap S) (A.envAt c.k g st.data) 151 + _ = _
    rw [hg 151 (by decide)]
    exact (BitVec.add_zero _).symm
  · rw [hg 150 (by decide)]
    exact hlt

/-- What the push leaves: the core, the safe bytes off the arguments' block, the arguments with the new one. -/
theorem push_core (_hpre : EntryPre c) (hL : Layout c) (hM : PredM c X) (h : AtP c X ap o a σ g st) (hA : ArgG k2 r g)
    (hlt : a.length < (g 150).toNat) (hm : Match (ap.envAt c.k g st.data) wAp.S0 st'.data) :
    PCore c X.u (c.es0 ++ X.es') X.bl (predOwn X g) X.tb σ st'.data.dmem ∧
      Same c σ σ ((⟨g 150, g 151⟩ : VecHdr).block 48) st.data.dmem st'.data.dmem ∧
      ArgsEl st'.data.dmem (g 151) (a ++ [(o, k2, r)]) := by
  have hw : writesWithin wAp.S0 limP = true := by
    have := push_ok.1
    simp only [pushOk, edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.1.2
  have hso := h.held.core.sofar
  have hblk := args_block hlt
  have hmem : (g 151, 48 * (g 150).toNat) ∈ predOwn X g := by rw [own_split, hblk]; simp
  have hlv := hso.live_of_lv (List.mem_append_right X.bl hmem)
  have hnw : NoWrap (g 151) (48 * (g 150).toNat) := (hso.apart.2.2 _ hlv).2.1
  have hr0 : (ap.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) :=
    region0 h.held.baseG (A := ap) (rest := [(179, 48)]) rfl
  have hr13 : (ap.envAt c.k g st.data).regions[13]? = some (g 179, 48) := by
    show (ap.regions g)[13]? = _
    rw [Merge.regions_of h.held.baseG (C := ap) (rest := [(179, 48)]) rfl]; rfl
  have h179 : g 179 = g 151 + BitVec.ofNat 64 (48 * a.length) := by
    have hal := h.held.at2.m.aliases argE 13 0 (by decide +kernel)
    rw [base_13 h.held.baseG (A := ap) (r := []) rfl, argE_eval (n := a.length) h.loop.aLen] at hal
    exact ((BitVec.add_zero _).symm.trans hal.symm)
  -- where the leaf writes
  have hsc : ∀ {x n : Nat} {p : BitVec 64}, x + n ≤ 2440 → InRange (c.R + BitVec.ofNat 64 x) n p →
      scratch c.m0 (c.S + segRunFrame) p := fun {x n p} hx hp ↦ by
    rcases Prep.win_wable hso hx hp [] with h1 | ⟨b, hb, hin⟩
    · exact h1
    · rw [List.append_nil] at hb
      exact absurd (Prep.win_stack hso (by omega) hp) (hso.obj_safe hL hb hin).2
  have hlimF : ∀ p, InLim (ap.envAt c.k g st.data) limP p →
      (InRange (c.R + BitVec.ofNat 64 240) 8 p ∨ InRange (c.R + BitVec.ofNat 64 1040) 8 p) ∨ InRange (g 179) 48 p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    have fr : ∀ {x : Nat}, x + 8 ≤ 2448 → (c.R - 8#64).toNat + (x + 8) ≤ p.toNat → p.toNat < (c.R - 8#64).toNat + (x + 16) →
        InRange (c.R + BitVec.ofNat 64 x) 8 p := fun {x} hx h1 h2 ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (Prep.win_noWrap hL (by decide) hx), Prep.win_toNat hL (by omega)]
      omega
    simp only [limP, limP0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> dsimp only at hb h1 h2
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hr0.symm.trans hb))
      exact .inl (.inl (fr (by decide) h1 h2))
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hr0.symm.trans hb))
      exact .inl (.inr (fr (by decide) h1 h2))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr13.symm.trans hb))
      refine .inr ?_
      rw [ProverX64V3Clmul.Runtime.inRange_iff (h.held.at2.wf.noWrap 13 _ _ hr13)]
      omega
  have hin : ∀ {p}, InRange (g 179) 48 p → InRange (g 151) (48 * (g 150).toNat) p := fun {p} hp ↦ by
    rw [h179] at hp
    exact inRange_sub (by omega) hp
  have hso' := hm.sameOutside_within h.held.at2.wf hw
  have hko : Kept st.data.dmem st'.data.dmem := hm.kept_ro h.held.at2.wf
  have hsame : SameOutside st.data.dmem st'.data.dmem fun p ↦ scratch c.m0 (c.S + segRunFrame) p ∨
      InRegions [(g 151, 48 * (g 150).toNat)] p := fun p hp ↦ hso' p fun hc ↦ hp <|
    (hlimF p hc).imp (fun h ↦ h.elim (hsc (by decide)) (hsc (by decide))) fun h ↦ ⟨_, List.mem_singleton_self _, hin h⟩
  have h64 : WordAt st'.data.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat :=
    h.held.core.site.inTask.of_agree fun i hi ↦ hso' _ fun hc ↦ by
      have hp : InRange (c.R + BitVec.ofNat 64 64) 8 (c.R + BitVec.ofNat 64 64 + BitVec.ofNat 64 i) := inRange_off0 hi
      rcases hlimF _ hc with (h1 | h1) | h1
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (Prep.win_noWrap hL (by decide) (by decide)), Prep.win_toNat hL (by decide)]
          at hp h1
        omega
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (Prep.win_noWrap hL (by decide) (by decide)), Prep.win_toNat hL (by decide)]
          at hp h1
        omega
      · exact (hso.live_safe hlv (hin h1)).2 (Prep.win_stack hso (by decide) hp)
  refine ⟨h.held.core.wrote hL (ws := [(g 151, 48 * (g 150).toNat)]) (fun b hb ↦ by
    rw [List.mem_singleton] at hb; subst hb; exact hmem) hko hsame h64, fun p hp hn ↦ ?_, ?_⟩
  · have hoff : ¬ InLim (ap.envAt c.k g st.data) limP p := fun hc ↦ by
      rcases hlimF p hc with h1 | h1
      · exact hp.2 (scratchRet_of_scratch (h1.elim (hsc (by decide)) (hsc (by decide))))
      · exact hn (by rw [hblk]; exact ⟨_, List.mem_singleton_self _, hin h1⟩)
    exact ⟨⟨⟨hp.1.1, hko p hp.1.2⟩, hp.2⟩, hso' p hoff⟩
  -- the arguments
  · have keep : ∀ {y n v : Nat}, y + n ≤ 48 * a.length → WordAt st.data.dmem (g 151 + BitVec.ofNat 64 y) n v →
        WordAt st'.data.dmem (g 151 + BitVec.ofNat 64 y) n v := fun {y n v} hy hwd ↦ hwd.of_agree fun i hi ↦
      hso' _ fun hc ↦ by
        have hp : InRange (g 151) (48 * (g 150).toNat) (g 151 + BitVec.ofNat 64 y + BitVec.ofNat 64 i) :=
          inRange_off (by omega)
        rcases hlimF _ hc with h1 | h1
        · exact (hso.live_safe hlv hp).2 (h1.elim (Prep.win_stack hso (by decide)) (Prep.win_stack hso (by decide)))
        · rw [h179] at h1
          unfold NoWrap at hnw
          have e1 : (g 151 + BitVec.ofNat 64 y + BitVec.ofNat 64 i).toNat = (g 151).toNat + (y + i) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have e2 : (g 151 + BitVec.ofNat 64 (48 * a.length)).toNat = (g 151).toNat + 48 * a.length := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1, e2] at h1
          omega
    have new : ∀ {x n v : Nat} {t : Sym}, x + n ≤ 48 → (∀ i < n, findWrite 13 (x + i) wAp.S0.mem = some (t, i)) →
        (t.eval (ap.envAt c.k g st.data)).toNat % 256 ^ n = v →
        WordAt st'.data.dmem (g 151 + BitVec.ofNat 64 (48 * a.length + x)) n v := fun {x n v t} hx hf hv ↦ by
      have := wordAt_of_write hm hr13 hx hf hv
      rwa [h179, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    have m64 : ∀ x : UInt64, x.toBitVec.toNat % 256 ^ 8 = x.toNat := fun x ↦ Nat.mod_eq_of_lt (by
      have := x.toBitVec.isLt
      show x.toBitVec.toNat < _
      omega)
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := push_mem
    have n1 := new (by decide) p1 (v := k2.word.c0.lane.toNat) (by show (g 184).toNat % _ = _; rw [hA.x0, m64])
    have n2 := new (by decide) p2 (v := k2.word.c1.lane.toNat) (by show (g 185).toNat % _ = _; rw [hA.x1, m64])
    have n3 := new (by decide) p3 (v := k2.word.c2.lane.toNat) (by show (g 183).toNat % _ = _; rw [hA.x2, m64])
    have n4 := new (by decide) p4 (v := k2.count) (by
      show (UnOp.apply .trunc .W32 (g 170)).toNat % _ = _
      rw [hA.n, trunc32_mod, Nat.mod_eq_of_lt hA.lt])
    have n5 := new (by decide) p5 (v := 2) (stT_eval (E := ap.envAt c.k g st.data) hA.s)
    have ho32 : o < 2 ^ 32 := by have := h.loop.oLt; have := hM.f1Low; omega
    have n6 := new (by decide) p6 (v := o) (by
      show (UnOp.apply .trunc .W32 (g 156)).toNat % _ = _
      rw [h.loop.g156, trunc32_mod, Nat.mod_eq_of_lt ho32])
    have n7 := new (by decide) p7 (v := r.lane.toNat) (by show (g 177).toNat % _ = _; rw [hA.r, m64])
    have e : ∀ x m : Nat, g 151 + BitVec.ofNat 64 x + BitVec.ofNat 64 m = g 151 + BitVec.ofNat 64 (x + m) := fun x m ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have cases : ∀ {i : Nat}, i < (a ++ [((o, k2, r) : Arg)]).length → i < a.length ∨ i = a.length := fun hi ↦ by
      rw [List.length_append, List.length_singleton] at hi; omega
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases cases hi with h1 | rfl
      · rw [List.getElem_append_left h1]
        have hk := h.loop.aEl.cell i h1
        refine ⟨keep (by omega) hk.c0, ?_, ?_, ?_, ?_⟩
        · have := hk.c1; rw [e _ 8] at this ⊢; exact keep (by omega) this
        · have := hk.c2; rw [e _ 16] at this ⊢; exact keep (by omega) this
        · have := hk.count; rw [e _ 24] at this ⊢; exact keep (by omega) this
        · have := hk.state; rw [e _ 28] at this ⊢; exact keep (by omega) this
      · rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact ⟨n1, by rw [e _ 8]; exact n2, by rw [e _ 16]; exact n3, by rw [e _ 24]; exact n4,
          by rw [e _ 28, hA.st]; exact n5⟩
    · rcases cases hi with h1 | rfl
      · rw [List.getElem_append_left h1]
        exact keep (by omega) (h.loop.aEl.off i h1)
      · rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact n6
    · rcases cases hi with h1 | rfl
      · rw [List.getElem_append_left h1]
        exact keep (by omega) (h.loop.aEl.ratio i h1)
      · rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact n7

/-- **The push's edge**, to a template whose windows' facts are given. -/
theorem push_edge (hpre : EntryPre c) (hL : Layout c) (hM : PredM c X) (h : AtP c X ap o a σ g st) (hA : ArgG k2 r g)
    (hlt : a.length < (g 150).toNat) (hm : Match (ap.envAt c.k g st.data) wAp.S0 st'.data)
    (hd : pushOk B wAp.S0 = true) (hpc : st'.pc = Host.addrOf (c.k + B.i)) {rest : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ rest) (hbd : B.bounds = spillAligned ++ []) (hborn : ∀ i < rest.length, 13 + i ∈ B.born)
    (hone : rest.length ≤ 1)
    (hW : ∀ q ∈ rest, WinS c st'.data.dmem (gOf (sg ap B wAp.S0) (ap.envAt c.k g st.data) q.1) q.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf (sg ap B wAp.S0) (ap.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf (sg ap B wAp.S0) (ap.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    PLoop c X B σ (gOf (sg ap B wAp.S0) (ap.envAt c.k g st.data)) st' ∧
      (∀ j ∈ loopGh, j ≠ 152 → gOf (sg ap B wAp.S0) (ap.envAt c.k g st.data) j = g j) ∧
      gOf (sg ap B wAp.S0) (ap.envAt c.k g st.data) 152 = BitVec.ofNat 64 (a.length + 1) := by
  obtain ⟨hc, -, -⟩ := push_core hpre hL hM h hA hlt hm
  simp only [pushOk, Bool.and_eq_true] at hd
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hd
  have hg : ∀ j ∈ loopGh, j ≠ 152 → gOf (sg ap B wAp.S0) (ap.envAt c.k g st.data) j = g j := fun j hj hn ↦ by
    show (sv _ _).eval _ = _
    have := List.all_eq_true.mp d3 j hj
    rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_iff] at this
    rw [this.resolve_left hn]
    rfl
  have hr13 : (ap.envAt c.k g st.data).regions[13]? = some (g 179, 48) := by
    show (ap.regions g)[13]? = _
    rw [Merge.regions_of h.held.baseG (C := ap) (rest := [(179, 48)]) rfl]; rfl
  have h1 := h.held.edge hL (B := B) hm hrs hbd hborn (.inl hone) hpc sg_low d1 (fun p hp ↦ by
    rcases inLim_append hp with hp | hp
    · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) d2 (fun _ h ↦ h) p
        (.inl (by
          obtain ⟨q, hq, h⟩ := hp
          exact ⟨q, List.mem_append_left _ hq, h⟩))).elim .inl fun h ↦ False.elim h
    · rcases inLim_append hp with hp | hp
      · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) d2 (fun _ h ↦ h) p
          (.inl (by
            obtain ⟨q, hq, h⟩ := hp
            exact ⟨q, List.mem_append_right _ hq, h⟩))).elim .inl fun h ↦ False.elim h
      · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
        rw [List.mem_singleton] at hq
        subst hq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr13.symm.trans hb))
        dsimp only at h1 h2
        have hal := h.held.at2.m.aliases argE 13 0 (by decide +kernel)
        rw [base_13 h.held.baseG (A := ap) (r := []) rfl, argE_eval (n := a.length) h.loop.aLen] at hal
        have h179 : g 179 = g 151 + BitVec.ofNat 64 (48 * a.length) := (BitVec.add_zero _).symm.trans hal.symm
        have W := h.held.core.win hL (b := g 151) (N := 48 * (g 150).toNat) (x := 48 * a.length) (n := 48)
          (List.mem_append_right _ (by rw [own_split, args_block hlt]; simp)) (by decide) (by omega)
        rw [← h179] at W
        have hin : InRange (g 179) 48 p := by
          rw [ProverX64V3Clmul.Runtime.inRange_iff W.noWrap]
          omega
        obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
        exact .inr (W.out i hi)) hW hal (fun _ hq ↦ absurd hq List.not_mem_nil) hc
  have hown : predOwn X (gOf (sg ap B wAp.S0) (ap.envAt c.k g st.data)) = predOwn X g := by
    unfold predOwn
    rw [hg 108 (by decide) (by decide), hg 109 (by decide) (by decide), hg 141 (by decide) (by decide),
      hg 140 (by decide) (by decide), hg 150 (by decide) (by decide), hg 151 (by decide) (by decide),
      hg 64 (by decide) (by decide), hg 65 (by decide) (by decide), hg 90 (by decide) (by decide)]
  rw [← hown] at h1
  refine ⟨h1, hg, ?_⟩
  show (sv _ _).eval _ = _
  rw [of_decide_eq_true d4]
  show BinOp.apply .add .W64 (g 152) (BitVec.ofNat 64 1) = _
  rw [h.loop.aLen, add_apply, ← BitVec.ofNat_add]

end

/-- **The argument pushed**: the next offset, or the loop's end. -/
theorem ap_step [Host] {c : Ctx} {X : PredX} {o : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
    {st : MachineState} {k2 : Cell} {r : K} (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c)
    (hM : PredM c X) {R : MachineState → Prop} (h : AtP c X ap o a σ g st) (hA : ArgG k2 r g)
    (hlt : a.length < (g 150).toNat)
    (hoff : predictOffset X.u.1 (X.at1 c) (X.at2 c) X.f1 o = some (some (o, k2, r)))
    (ke : ∀ a' σ' g' st', AtE c X pe a' σ' g' st' → Eventually (step1 Host.exe) R st')
    (kl : ∀ a' σ' g' st', o + 1 < X.f1.length → AtP c X pl (o + 1) a' σ' g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hargs := predTo_push h.loop.args hoff
  have hlast := ev_last (E := ap.envAt c.k g st.data) h.loop.ghosts.f1Len h.loop.g156
    (Nat.lt_of_le_of_lt hM.f1Low (by decide)) h.loop.oLt
  have hba : ∀ y ∈ (⟨g 150, g 151⟩ : VecHdr).block 48, y ∈ X.bl ++ predOwn X g := fun y hy ↦ by
    unfold predOwn; simp only [List.mem_append]; tauto
  refine At2.walkB hp h.held.at2 wAp ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have ho : X.f1.length = o + 1 := of_decide_eq_true (hlast.symm.trans hc'.1)
    obtain ⟨hc, hs, hel⟩ := push_core hpre hL hM h hA hlt hm
    obtain ⟨h1, hg, h152⟩ := push_edge hpre hL hM h hA hlt hm push_ok.2.1 hpc (B := pe) (rest := []) rfl rfl
      (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (Nat.zero_le _) (fun _ hq ↦ absurd hq List.not_mem_nil)
      fun _ hq ↦ absurd hq List.not_mem_nil
    have hE : ∀ j ∈ endGh, gOf (sg ap pe wAp.S0) (ap.envAt c.k g st.data) j = g j := fun j hj ↦
      hg j (List.mem_append_left _ hj) (fun e ↦ by subst e; revert hj; decide)
    exact ke _ σ _ st' ⟨h1,
      { ghosts := h.loop.ghosts.congr hE
        data := h.loop.data.move h.loop.ghosts h.held.core hs (own_off h.held.core.apart) fun j hj ↦ hE j (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl <;> decide)
        args := ho ▸ hargs
        aLen := by rw [h152, List.length_append]; rfl
        aCap := by
          rw [hg 150 (by decide) (by decide), List.length_append]
          exact hlt
        aEl := by rw [hg 151 (by decide) (by decide)]; exact hel }⟩
  · have ho : ¬ X.f1.length = o + 1 := of_decide_eq_false (hlast.symm.trans hc'.1)
    have ho' : o + 1 < X.f1.length := by have := h.loop.oLt; omega
    obtain ⟨hc, hs, hel⟩ := push_core hpre hL hM h hA hlt hm
    obtain ⟨e1, e2, e3⟩ := of_decide_eq_true push_ok.2.2
    have ev : ∀ {j : Nat} {x : Sym}, sv (sg ap pl wAp.S0) j = x →
        gOf (sg ap pl wAp.S0) (ap.envAt c.k g st.data) j = x.eval (ap.envAt c.k g st.data) := fun hj ↦ by
      show (sv _ _).eval _ = _
      rw [hj]
    have g156 : gOf (sg ap pl wAp.S0) (ap.envAt c.k g st.data) 156 = BitVec.ofNat 64 (o + 1) := by
      rw [ev e1]
      show BinOp.apply .add .W64 (g 156) (BitVec.ofNat 64 1) = _
      rw [h.loop.g156, add_apply, ← BitVec.ofNat_add]
    have g157 : gOf (sg ap pl wAp.S0) (ap.envAt c.k g st.data) 157 = g 90 + BitVec.ofNat 64 (32 * (o + 1) + 28) := by
      rw [ev e2]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 157) = _
      rw [add_apply, h.loop.g157, next_curs]
    have g158 : gOf (sg ap pl wAp.S0) (ap.envAt c.k g st.data) 158 =
        gOf (sg ap pl wAp.S0) (ap.envAt c.k g st.data) 157 + BitVec.ofNat 64 18446744073709551588 := by
      have a157 : gOf (sg ap pl wAp.S0) (ap.envAt c.k g st.data) 157 = BitVec.ofNat 64 32 + g 157 :=
        (ev e2).trans (add_apply _ _)
      rw [ev e3, a157]
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 157))
        (BitVec.ofNat 64 18446744073709551588) = _
      rw [add_apply, add_apply]
    have hg' : BaseG c X.it (gOf (sg ap pl wAp.S0) (ap.envAt c.k g st.data)) := h.held.baseG.of_gOf sg_low fun _ ↦ rfl
    obtain ⟨h1, hg, h152⟩ := push_edge hpre hL hM h hA hlt hm push_ok.1 hpc (B := pl) (rest := [(158, 32)]) rfl rfl
      (fun i hi ↦ by
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        decide) (Nat.le_refl _) (fun q hq ↦ by
        rw [List.mem_singleton] at hq
        subst hq
        dsimp only
        rw [g158, g157, cur_base]
        exact hc.win hL f1_own (by decide) (by omega)) fun q hq ↦ by
        have hq' : q ∈ [(Sym.var 157, 13, (28 : Int))] := hq
        rw [List.mem_singleton] at hq'
        subst hq'
        dsimp only
        rw [base_13 hg' (A := pl) (r := []) rfl, g158]
        exact cur_alias _
    have hE : ∀ j ∈ endGh, gOf (sg ap pl wAp.S0) (ap.envAt c.k g st.data) j = g j := fun j hj ↦
      hg j (List.mem_append_left _ hj) (fun e ↦ by subst e; revert hj; decide)
    exact kl _ σ _ st' ho' ⟨h1,
      { ghosts := h.loop.ghosts.congr hE
        data := h.loop.data.move h.loop.ghosts h.held.core hs (own_off h.held.core.apart) fun j hj ↦ hE j (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl | rfl <;> decide)
        oLt := ho'
        g156 := g156
        g157 := by rw [hE 90 (by decide)]; exact g157
        args := hargs
        aLen := by rw [h152, List.length_append]; rfl
        aCap := by
          rw [hg 150 (by decide) (by decide), List.length_append]
          exact hlt
        aEl := by rw [hg 151 (by decide) (by decide)]; exact hel
        g153 := by rw [hg 153 (by decide) (by decide)]; exact h.held.core.maWord hL hs hba (x := 736) (by decide) h.loop.g153
        g154 := by rw [hg 154 (by decide) (by decide)]; exact h.held.core.maWord hL hs hba (x := 8) (by decide) h.loop.g154
        g155 := by rw [hg 155 (by decide) (by decide)]; exact h.held.core.maWord hL hs hba (x := 16) (by decide) h.loop.g155 }⟩

/-- **The argument found** (975): pushed, after `grow_one` if the `Vec` is full. -/
theorem ag_step [Host] {c : Ctx} {X : PredX} {o : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
    {st : MachineState} {k2 : Cell} {r : K} (hp : PlacedBut 2006 code c.k) (hpre : EntryPre c) (hL : Layout c)
    (hM : PredM c X) (hgrow : GrowOneAbortFor argGrowOneSym 48 8 c.rt (c.S + walkFrame))
    {R : MachineState → Prop} (h : AtP c X ag o a σ g st) (hA : ArgG k2 r g)
    (hoff : predictOffset X.u.1 (X.at1 c) (X.at2 c) X.f1 o = some (some (o, k2, r)))
    (kf : ∀ st', AllocAbort st' → R st')
    (ke : ∀ a' σ' g' st', AtE c X pe a' σ' g' st' → Eventually (step1 Host.exe) R st')
    (kl : ∀ a' σ' g' st', o + 1 < X.f1.length → AtP c X pl (o + 1) a' σ' g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h' : AtP c X ag' o a σ g st := ⟨h.held.ret 985 (by decide +kernel), h.loop⟩
  have hlen : a.length < 2 ^ 64 := by
    have := predTo_len h.loop.args
    have := h.loop.oLt
    have := hM.f1Low
    omega
  have h152 : (g 152).toNat = a.length := by rw [h.loop.aLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have htest : (SBool.not (.cmp .eq .W64 (.var 152) (.var 150))).eval (ag'.envAt c.k g st.data) = !(g 152 == g 150) := rfl
  refine At2.walkB hp h'.held.at2 wAg ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st1 ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have hne : ¬ g 152 = g 150 := by
      have := htest.symm.trans hc'.1
      simpa using this
    have hlt : a.length < (g 150).toNat := Nat.lt_of_le_of_ne h.loop.aCap fun e ↦
      hne (BitVec.eq_of_toNat_eq (h152.trans e))
    obtain ⟨g', h1, h2, h3⟩ := to_ap hpre hL h' hA hlt rfl hm ap_ok.1 ap_ok.2.2.1 ap_ok.2.2.2.2.1 hpc
    exact ap_step hp hpre hL hM h1 h2 h3 hoff ke kl
  · have heq : g 152 = g 150 := by
      have := htest.symm.trans hc'.1
      simpa using this
    refine (args_grow hpre hL hM hgrow h' hA hm hpc (by rw [← heq, h152])).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨σ', g2, h3, h4, h5⟩ | h2
    · refine At2.walkB hp h3.held.at2 wAgG ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
      obtain ⟨g', h1, h2, h3⟩ := to_ap hpre hL h3 h4 h5 rfl hm ap_ok.2.1 ap_ok.2.2.2.1 ap_ok.2.2.2.2.2 hpc
      exact ap_step hp hpre hL hM h1 h2 h3 hoff ke kl
    · exact .done _ (kf st2 h2)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
