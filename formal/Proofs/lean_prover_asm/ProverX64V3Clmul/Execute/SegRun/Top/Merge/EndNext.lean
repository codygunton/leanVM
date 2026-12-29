module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EndRun

/-!
# The streams' cursors at the merge's end in `segments::run` (x86-64): the edges

`curs_next`: into a loop's cut (`3584`, `3607`), whose windows are at a cursor of the streams and one of `end`'s;
`win_cov`: the window's stores are outer memory.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Run)
open ProverAsm.Model.Segments (Start)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Trace (add_apply add_ofNat_apply mul_apply)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem (memBytes)
open ProverX64V3Clmul.Execute.SegRun (runBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.Ends (cT_eval)
open ProverX64V3Clmul.Trace (ofNat_toNat')

public section

variable [Host] {c : Ctx} {it o a : BitVec 64} {h : VecHdr} {r : Run} {S : Start} {mx k : Nat} {d0 d d' : DataMem}
variable {A B : Cut2} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **Into a loop's cut** `B`, whose windows are `s1` bytes at cursor `k` of the streams and `s2` bytes of `end`'s. -/
theorem curs_next (hL : Layout c) (C : EndCtx c o a h r.streams.size S d0) (hg : BaseG c it g) (h45 : g 45 = o)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A (fun _ _ ↦ True) g st c.rel) {T : SState}
    (hm : Match (A.envAt c.k g st.data) T st'.data) (hpc : st'.pc = Host.addrOf (c.k + B.i))
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1) {s1 s2 : Nat} {a1 a2 : Sym}
    (hrs : B.rs = Serial.baseRs ++ [outR, (46, s1), (47, s2)])
    (hal : B.aliases = [outAl, (a1, 14, 0), (a2, 15, 0)]) (hbd : B.bounds = Serial.spillAligned ++ evAligned)
    (hborn : 14 ∈ B.born ∧ 15 ∈ B.born) {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 14 T lim = true)
    (hcov : ∀ p, InLim (A.envAt c.k g st.data) (A.dirty ++ lim) p →
      InLim (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) B.dirty p ∨ Out c p)
    (hdf : st'.data.df = false) (hR : EndRun c h r S mx d0 st'.data.dmem k) (hk : k < r.streams.size)
    (e45 : gOf σ (A.envAt c.k g st.data) 45 = g 45) (e46 : gOf σ (A.envAt c.k g st.data) 46 = nextAt h k)
    (e47 : gOf σ (A.envAt c.k g st.data) 47 = a + BitVec.ofNat 64 (8 * k)) (h1 : 0 < s1) (h2 : 0 < s2)
    (l1 : 40 * k + 32 + s1 ≤ 40 * h.cap.toNat) (l2 : 8 * k + s2 ≤ 8 * S.cursors.length)
    (v1 : a1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) = nextAt h k)
    (v2 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).load 0 136 8 = a →
      a2.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) = a + BitVec.ofNat 64 (8 * k)) :
    CursSt c it o a h r S mx d0 B k (gOf σ (A.envAt c.k g st.data)) st' := by
  have hg' : BaseG c it (gOf σ (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  have hRg := regions_of hg' hrs
  have hn : 0 < r.streams.size := Nat.zero_lt_of_lt hk
  -- arithmetic apart from the machine's words
  obtain ⟨hl, z1⟩ : 0 < S.cursors.length ∧ 0 + 8 * S.cursors.length ≤ 8 * S.cursors.length := by
    clear * - h2 l2
    omega
  have hb0 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (B.regions _)[0]? = _ by rw [hRg]; rfl)
  have hb14 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 14 = gOf σ (A.envAt c.k g st.data) 46 :=
    Env.base_eq (n := s1) (show (B.regions _)[14]? = _ by rw [hRg]; rfl)
  have hb15 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base 15 = gOf σ (A.envAt c.k g st.data) 47 :=
    Env.base_eq (n := s2) (show (B.regions _)[15]? = _ by rw [hRg]; rfl)
  have W1 : WinW c st'.data.dmem o (gOf σ (A.envAt c.k g st.data) 46) s1 := by
    rw [e46, nextAt_eq]
    exact (C.winS _ _ h1 hn l1).kept hR.kept
  have W2 : WinW c st'.data.dmem o (gOf σ (A.envAt c.k g st.data) 47) s2 := by
    rw [e47]
    exact (C.winA _ _ h2 l2).kept hR.kept
  have hap : Apart (gOf σ (A.envAt c.k g st.data) 46) s1 (gOf σ (A.envAt c.k g st.data) 47) s2 := by
    have hA0 := C.winA 0 (8 * S.cursors.length) (Nat.mul_pos (by decide) hl) z1
    have nwA : NoWrap a (8 * S.cursors.length) := by
      have := hA0.ok.noWrap
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [e46, e47, nextAt_eq]
    exact apart_win (C.noWrap hn) h1 l1 (apart_swap (apart_win nwA h2 l2 (apart_swap (C.apart hn hl))))
  refine ⟨hg', e45.trans h45, e46, e47, hdf, hR, ?_⟩
  refine win_next_of (B := B) hL hg hA hm (rest := [(46, s1), (47, s2)]) (al := [(a1, 14, 0), (a2, 15, 0)])
    (bd := evAligned) hrs hal hbd hpc hσ hok hcov ?_ (fresh_rw hg' hrs (fun x hx ↦ ?_) (fun q hq ↦ ?_)
      fun x y q q' hne hx hy ↦ ?_) (fun q hq ↦ ?_) (evAligned_ok hL hg' (show (B.regions _)[0]? = _ by rw [hRg]; rfl))
    trivial
  · rw [e45, h45]
    exact hR.frame C C.w176 (by decide)
  · simp only [List.length_cons, List.length_nil] at hx
    rcases lt_two_cases hx with rfl | rfl
    exacts [hborn.1, hborn.2]
  · rw [e45, h45]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    exacts [W1, W2]
  · have h1 := (List.getElem?_eq_some_iff.mp hx).1
    have h2 := (List.getElem?_eq_some_iff.mp hy).1
    simp only [List.length_cons, List.length_nil] at h1 h2
    rcases two_cases h1 h2 hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      exact hap
    · obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      exact apart_swap hap
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show a1.eval _ = Env.base _ 14 + 0#64
      rw [v1, hb14, e46, BitVec.add_zero]
    · have l128 : (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).load 0 136 8 = a :=
        (load_of (off := 136) hb0 (by
          rw [show c.R - 8#64 + BitVec.ofNat 64 136 = c.R + BitVec.ofNat 64 128 from frame_add c 128]
          exact hR.frame C C.w128 (by decide))).trans (ofNat_toNat' _)
      show a2.eval _ = Env.base _ 15 + 0#64
      rw [v2 l128, hb15, e47, BitVec.add_zero]

/-- **The window's stores are outer memory**, the rest of a leaf's writes the next cut's. -/
theorem win_cov (C : EndCtx c o a h r.streams.size S d0) {σ : List (Nat × Sym)} {w : Nat}
    (hr : (A.regions g)[14]? = some (nextAt h k, w)) (hw : 0 < w) (hk : k < r.streams.size)
    (hl : 40 * k + 32 + w ≤ 40 * h.cap.toNat)
    (hcov : (A.dirty ++ Serial.writable).all (covered σ [] A B) = true) (p : BitVec 64)
    (hp : InLim (A.envAt c.k g st.data) (A.dirty ++ (Serial.writable ++ [(14, 0, w)])) p) :
    InLim (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) B.dirty p ∨ Out c p := by
  obtain ⟨l, hl', b, sz, hb, h3, h4⟩ := hp
  rw [← List.append_assoc] at hl'
  rcases List.mem_append.mp hl' with hl' | hl'
  · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov (fun _ h ↦ h) p
      (.inl ⟨l, hl', b, sz, hb, h3, h4⟩)).elim .inl fun h ↦ False.elim h
  · obtain rfl := List.mem_singleton.mp hl'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hb))
    have W := (C.winS _ _ hw (Nat.zero_lt_of_lt hk) hl).ok
    rw [← nextAt_eq] at W
    have hnw := W.noWrap
    unfold NoWrap at hnw
    dsimp only at h3 h4
    have e : p = nextAt h k + BitVec.ofNat 64 (p.toNat - (nextAt h k).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e]
    exact .inr (W.out _ (by omega))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
