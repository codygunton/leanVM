module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Phase
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipInline
public import ProverX64V3Clmul.KeccakGkr.Skip.Fresh
import ProverAsm.Heavy

/-!
# The skip phase of `prove_layer`, on the inline path (x86-64)

`skip_phase`: from the caller's state at `2425` (`SkipPhase`) to the first directive after the phase (`2952`,
`.LBB228_353`), with the ternary points' sums at `Z` (`PhaseOut`); or a refused allocation, the phase's own or the claim's; or, with two threads, `drain`'s entry, where
the pool's path starts.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Field.Powers ProverAsm.FieldE
open ProverX64V3Clmul.DispKit hiding wBytes
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip

@[expose] public section

/-- The frame's ranges written from `2425` to `2952`. -/
abbrev phDr : List (Nat × Nat) := stDirty ++ [(48, 52), (80, 88)] ++ tlDr

/-- **The caller's bytes**: data memory, none the runtime's, off the frame and the stack below it. -/
def Plain [Kraken.Labels] (c : DispCtx) (σ : RtState) (m : MachineData) (q : BitVec 64) : Prop :=
  (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ skipK.Stk c q

/-- The bytes of the constants that `powers` and `mixed_points` read. -/
def ConstB [Kraken.Labels] (q : BitVec 64) : Prop :=
  InRange (addrOf oneLabel) 4 q ∨ InRange (addrOf spillLabel) 16 q ∨ InRange (addrOf lowLbl) 144 q ∨ InRange (addrOf higLbl) 64 q

/-- **What `prove_layer` holds at `2425`** for the whole skip phase, what its body before it must give: the state for
the dispatch (`SkipStart`), the words that the code after it reads (`TailWords`), the constants and the group weights'
block apart from what the threads share with a dispatch. -/
structure SkipPhase [Kraken.Labels] (c : DispCtx) (M : SkipModel) (WitInv : DataMem → Prop) (WitFp : BitVec 64 → Prop)
    (W R q G : BitVec 64) (lg gcap : Nat) (s : F192) (bin : ℕ → F192) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop where
  start : SkipStart c (Plain c σ m) M WitInv WitFp W R q G lg σ lines m
  words : TailWords c (Plain c σ m) G gcap s bin σ m.dmem
  constOff : ∀ x, ConstB x → ¬ c.X.Shared lines m.dmem x
  gOff : ∀ x, InRange G (24 * gcap) x → ¬ c.X.Shared lines m.dmem x ∧
    (∀ i < c.X.T, ¬ InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes x ∧ ¬ ThreadWord c.X.tbs i x) ∧
    ∀ i < 8, x ≠ addrOf skipK.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i

/-- **The phase's end** (`2952`) from the caller's `m0`: the clauses of `TCallPost` for the phase, the block it frees
`(G, 24 gcap)`, the one it hands out `(Z, 1944)`, the ternary points' sums. -/
structure PhaseOut [Kraken.Labels] (c : DispCtx) (M : SkipModel) (G : BitVec 64) (gcap : Nat) (s : F192) (bin : ℕ → F192)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m0 : MachineData) (Z : BitVec 64) (σ' : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.base + 16#64
  df : m.df = false
  rbx : reg m .rbx = Z
  sums : SumsAt m.dmem Z s (mixedTotals M.W M.step M.blocks M.ws M.gs) bin
  /-- Data memory stays, but the runtime's and the freed block. -/
  kept : KeptOff (fun q ↦ σ.own q ∨ InRange G (24 * gcap) q) m0.dmem m.dmem
  /-- Memory changes only in the frame and below it, the runtime's memory, unmapped memory, the freed block and the
  dispatch's shared bytes. -/
  same : SameOutside m0.dmem m.dmem fun q ↦ skipK.Stk c q ∨ σ.own q ∨ (m0.dmem.get? q).isNone ∨ InRange G (24 * gcap) q ∨
    c.X.Shared lines m0.dmem q
  /-- The frame changes only in `phDr`. -/
  frame : ∀ j < 74480, OffR phDr j → m.dmem.get? (c.base + BitVec.ofNat 64 j) = m0.dmem.get? (c.base + BitVec.ofNat 64 j)
  own : ∀ q, σ'.own q → σ.own q ∨ (m0.dmem.get? q).isNone ∨ InRange G (24 * gcap) q
  live : ∀ b ∈ σ.live, b ≠ (G, 24 * gcap) → b ∈ σ'.live
  threads : SameThreads σ σ'
  hole : HoleKept m0 m
  /-- The handed-out block. -/
  zLive : (Z, 1944) ∈ σ'.live
  zFrom : ∀ q, InRange Z 1944 q → (σ.own q ∨ (m0.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ (m.dmem.get? q).isSome ∧
    ¬ c.X.Shared lines m.dmem q
  /-- The dispatch's context again (its runtime state, the pool, the lines), as the next dispatch asks it. -/
  head : HeadInv skipK c σ' lines m
  since : 2 ≤ c.X.T → CallSince c.X.T c.X.p c.X.wp [(G, 24 * gcap)] σ lines m0.dmem σ' lines m.dmem

end

public section

section
variable [Kraken.Labels] {c : DispCtx} {lines : Nat → BitVec 64 × Nat}

/-- The shared bytes are the same where the workers' array is. -/
theorem shared_arr {d d' : DataMem} (h : 2 ≤ c.X.T → ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → d'.get? q = d.get? q) (p : BitVec 64) :
    c.X.Shared lines d' p ↔ c.X.Shared lines d p := by
  have := poolMem_congr_of (p := c.X.p) h
  unfold DispPool.Shared DispPool.W
  rw [this]

end

section
variable [Host] {k kn kp : Nat} {c : DispCtx} {M : SkipModel} {WitInv : DataMem → Prop} {WitFp : BitVec 64 → Prop}
  {W R q G : BitVec 64} {lg gcap : Nat} {s : F192} {bin : ℕ → F192} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {Stp : MachineState → Prop}

/-- **The skip phase on the inline path**, `Stp` the stops of the claim. -/
theorem skip_phase (hp : Placed code k) (hpn : Placed PolyEvalNew.code kn)
    (hpp : Placed ProverX64V3Clmul.Field.FieldPowers.code kp) {Si Sp Sd Sw : Nat} (hSi : Si + 8 ≤ c.S)
    (hSd : Sd + drainFrame + 8 ≤ c.S) (hSw : Sw + 8 ≤ c.S) (hSp : Sp + 6760 ≤ c.S) (hwake : FutexWakeSpec Sw)
    (hpm : PosixMemalignSpec c.rt Sp) (hmal : MallocSpec c.rt Sp) (hca : CallocSpec c.rt Sp) (hfree : FreeSpec c.rt Sp)
    (hset : MemsetSpec c.rt Sp) (hmove : MemmoveSpec c.rt Sp) (hmc : MemcpySpec c.rt Sp) (hwf : WitFrame WitInv WitFp) {vt : BitVec 64}
    (hrun : ∀ p, Closure1Run Stp c.rt Si c.X.tbs c.X.off (skipE c p W R q G) M vt WitInv WitFp (fun _ ↦ False) fun _ _ ↦ True)
    {st : MachineState} (H : SkipPhase c M WitInv WitFp W R q G lg gcap s bin σ lines st.data)
    (hpc : st.pc = Host.addrOf (k + 2425)) :
    Eventually (step1 Host.exe) (fun st' ↦ (StageStop (layerStage k) st st' ∨ Stp st') ∨
      (st'.pc = Host.addrOf (k + 2952) ∧ ∃ Z σ', PhaseOut c M G gcap s bin σ lines st.data Z σ' st'.data) ∨
      ∃ p σ1 s1, AtStart k c (Plain c σ st.data) M WitInv WitFp W R q G σ lines st.data p σ1 s1 ∧
        AtDrain skipK k c M.tasks Sd s1.data st') st := by
  have S0 := H.start
  have TW := H.words
  refine Eventually.bind (eventually_reaches (start_run hp (by omega : Sp + 8 ≤ c.S) hpm hwf S0 hpc)) fun s1 ⟨h1, z1⟩ ↦ ?_
  rcases h1 with h1 | ⟨p, σ1, S⟩
  · exact .done _ (.inl (.inl h1))
  refine Eventually.bind (eventually_reaches (skip_dispatch hp hSi hSd hSw hwake hwf S.head S0.tasks.1 S.site (hrun p))) fun s2 ⟨h2, z2⟩ ↦ ?_
  rcases h2 with h2 | ⟨σ2, lines', D⟩ | h2
  · exact .done _ (.inl (.inr h2))
  swap
  · exact .done _ (.inr (.inr ⟨p, σ1, s1, S, h2⟩))
  obtain ⟨rfl, pl, tv, N⟩ := mid_of_done S0 S D
  -- the shared bytes are the same at the four memories
  have hsh1 : ∀ x, c.X.Shared lines' s1.data.dmem x ↔ c.X.Shared lines' st.data.dmem x :=
    shared_iff S0.shX fun x hx ↦ (S.ls.keep x hx).1
  have hsh2 : ∀ x, c.X.Shared lines' s2.data.dmem x ↔ c.X.Shared lines' st.data.dmem x := fun x ↦
    (shared_arr N.arr x).trans (hsh1 x)
  -- a caller's byte that no thread shares keeps its value to the dispatch's end
  have hv2 : ∀ x, Plain c σ st.data x → ¬ c.X.Shared lines' st.data.dmem x → s2.data.dmem.get? x = st.data.dmem.get? x :=
    fun x hx hns ↦ (N.same x hx (fun h ↦ hns (shared_it h)) (fun h ↦ hns ((hsh1 x).mp (.inl (.inl ⟨h.1, h⟩))))
      fun i hi h ↦ hns (.inl (.inr (.inr ⟨i, hi, h⟩)))).trans (S.ls.keep x hx).1
  have hoffM : ∀ {o n : Nat}, o + n ≤ 74480 → (∀ ab ∈ phDr, o + n ≤ ab.1 ∨ ab.2 ≤ o) → ∀ j < n,
      s2.data.dmem.get? (c.base + BitVec.ofNat 64 (o + j)) = st.data.dmem.get? (c.base + BitVec.ofNat 64 (o + j)) :=
    fun {o n} h1 h2 j hj ↦ (N.frame _ (by omega) fun ab hab ↦ by
      have := h2 ab ((by decide : ∀ ab ∈ [(0, 16), (48, 52), (80, 88)], ab ∈ phDr) ab hab); omega).trans
      (S.ls.frame _ (by omega) fun ab hab ↦ by
        have := h2 ab (List.mem_append_left _ (List.mem_append_left _ hab)); omega)
  have hwM : ∀ {o v : Nat}, o + 8 ≤ 74480 → (∀ ab ∈ phDr, o + 8 ≤ ab.1 ∨ ab.2 ≤ o) →
      WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 v → WordAt s2.data.dmem (c.base + BitVec.ofNat 64 o) 8 v :=
    fun h1 h2 hw ↦ hw.of_agree fun j hj ↦ by rw [add_add_ofNat]; exact hoffM h1 h2 j hj
  have heM : ∀ {o : Nat} {e : F192}, o + 24 ≤ 74480 → (∀ ab ∈ phDr, o + 24 ≤ ab.1 ∨ ab.2 ≤ o) →
      F192At st.data.dmem (c.base + BitVec.ofNat 64 o) e → F192At s2.data.dmem (c.base + BitVec.ofNat 64 o) e :=
    fun h1 h2 hw ↦ f192_keep hw fun j hj ↦ by rw [add_add_ofNat]; exact hoffM h1 h2 j hj
  have hw1 : ∀ {o v : Nat}, o + 8 ≤ 74480 → 88 ≤ o → WordAt s1.data.dmem (c.base + BitVec.ofNat 64 o) 8 v →
      WordAt s2.data.dmem (c.base + BitVec.ofNat 64 o) 8 v := fun h1 h2 hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_add_ofNat]
    refine N.frame _ (by omega) fun ab hab ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl <;> simp only <;> omega
  have hpl1 : (p, 128 * c.X.T) ∈ σ1.live := by rw [S.live]; exact List.mem_cons_self
  have hT64 : c.X.T < 2 ^ 57 := by
    have : 128 * c.X.T < 2 ^ 63 := Nat.lt_trans (S.ls.rt.2.1.2.2 _ hpl1).2.2.2.1 (by decide)
    omega
  have hT1 : 1 ≤ c.X.T := by have := S0.head.pub.w0; omega
  have hl01 : ∀ b ∈ σ.live, b ∈ σ1.live := fun b hb ↦ by rw [S.live]; exact List.mem_cons_of_mem _ hb
  have TW2 : TailWords c (Plain c σ st.data) G gcap s bin σ2 s2.data.dmem :=
    { evalC := TW.evalC.keep fun x hx ↦ hv2 x (hx.elim (TW.evalC.oneX x) (TW.evalC.spillX x)).1
        (H.constOff x (hx.elim .inl fun h ↦ .inr (.inl h)))
      idxC := TW.idxC.keep fun x hx ↦ hv2 x (hx.elim (TW.idxC.highX x) (TW.idxC.lowX x)).1
        (H.constOff x (hx.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr h))))
      sAt := heM (by decide) (by decide) TW.sAt
      binAt := fun j hj ↦ heM (by omega) (fun ab hab ↦ by
        have := (by decide : ∀ ab ∈ phDr, ab.2 ≤ 4944 ∨ 5328 ≤ ab.1) ab hab; omega) (TW.binAt j hj)
      gcapW := hwM (by decide) (by decide) TW.gcapW
      gptrW := hwM (by decide) (by decide) TW.gptrW
      gcap0 := TW.gcap0, gLive := N.live _ (hl01 _ TW.gLive), gX := TW.gX }
  refine (tail_run hp hpn hpp hSp hmal hca hfree hset hmove hmc hT1 hT64 N.pc N.hp N.nodup N.slots
    (hw1 (by decide) (by decide) S.cap) (hw1 (by decide) (by decide) S.bytes) (hw1 (by decide) (by decide) S.ptr)
    (N.r12.trans S.r12) N.r13 TW2).mono fun s3 h3 ↦ ?_
  rcases h3 with h3 | ⟨pc3, Z, σ3, T⟩
  · exact .inl (.inl (layer_up h3 (z1.trans z2)))
  refine .inr (.inl ⟨pc3, Z, σ3, ?_⟩)
  -- the caller's bytes but the freed block
  have hY : ∀ x, OffG (Plain c σ st.data) G (24 * gcap) x → (s3.data.dmem.get? x).isSome ∧ ¬ σ3.own x := fun x hx ↦ (T.ls.keep x hx).2
  have hshY : ∀ x, c.X.Shared lines' st.data.dmem x → OffG (Plain c σ st.data) G (24 * gcap) x := fun x hx ↦
    ⟨S0.shX x hx, fun h ↦ (H.gOff x h).1 hx⟩
  have hlvO : ∀ b ∈ σ.live, ∀ x, InRange b.1 b.2 x → (st.data.dmem.get? x).isSome ∧ ¬ σ.own x := fun b hb x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Skip.eq_add_of_inRange hx
    exact ⟨(S0.head.rt.2.1.2.2 b hb).1 i hi, S0.head.rt.2.1.1 b hb i hi⟩
  have hSl : ∀ b ∈ σ.live, b ∉ mBlocks pl 0 c.X.T ++ [(p, 128 * c.X.T)] := fun b hb h ↦ by
    rcases List.mem_append.mp h with h | h
    · exact N.newB b h (hl01 b hb)
    · rw [List.mem_singleton] at h; subst h
      have hpos : 0 < (p, 128 * c.X.T).2 := (S0.head.rt.2.1.2.2 _ hb).2.2.2.2.1
      obtain ⟨h1, h2⟩ := hlvO _ hb p (inRange_self hpos)
      exact h2 ((S.off p (inRange_self hpos)).2.2 h1)
  have hhead : HeadInv skipK c σ3 lines' s3.data :=
    headInv_move N.head T.ls (fun x hx ↦ hshY x ((hsh2 x).mp hx))
      (fun i hi x hx ↦ ⟨S0.cellX i hi x hx, fun h ↦ ((H.gOff x h).2.1 i hi).1 hx⟩)
      (fun i hi x hx ↦ ⟨S0.wordX i hi x hx, fun h ↦ ((H.gOff x h).2.1 i hi).2 hx⟩)
      (fun i hi ↦ ⟨S0.vtX i hi, fun h ↦ (H.gOff _ h).2.2 i hi rfl⟩) T.threads
      (fun i hi hl ↦ by
        have hpos := (N.hp.ls.rt.2.1.2.2 _ hl).2.2.2.2.1
        have hs : c.X.Shared lines' st.data.dmem (lineBlock (lines' i)).1 := .inl (.inr (.inr ⟨i, hi, inRange_self hpos⟩))
        refine T.live _ hl (fun h ↦ N.hp.offX _ h _ (inRange_self hpos) (S0.shX _ hs)) fun h ↦ ?_
        rw [h] at hs hpos
        exact (H.gOff _ (inRange_self hpos)).1 hs)
      fun b hb ↦ (T.back b hb).imp_right fun h x hx hx' ↦ (h x hx).1 hx'.1
  have hkept : KeptOff (fun x ↦ σ.own x ∨ InRange G (24 * gcap) x) st.data.dmem s3.data.dmem := fun x hn hm ↦ by
    by_cases hs : skipK.Stk c x
    · exact (T.ls.stk x hs).1
    · exact (hY x ⟨⟨hm, fun h ↦ hn (.inl h), hs⟩, fun h ↦ hn (.inr h)⟩).1
  have hown : ∀ x, σ3.own x → σ.own x ∨ (st.data.dmem.get? x).isNone ∨ InRange G (24 * gcap) x := fun x hx ↦ by
    by_contra hn
    rw [not_or, not_or] at hn
    have hm : (st.data.dmem.get? x).isSome := by
      cases h : st.data.dmem.get? x with
      | none => rw [h] at hn; exact absurd rfl hn.2.1
      | some _ => rfl
    by_cases hs : skipK.Stk c x
    · exact (T.ls.stk x hs).2.1 hx
    · exact (hY x ⟨⟨hm, hn.1, hs⟩, hn.2.2⟩).2 hx
  have hthr : SameThreads σ σ3 := ⟨T.threads.1.trans (N.threads.1.trans S.threads.1), T.threads.2.trans (N.threads.2.trans S.threads.2)⟩
  have hsh3 : ∀ x, c.X.Shared lines' s3.data.dmem x ↔ c.X.Shared lines' st.data.dmem x := fun x ↦
    (shared_arr (fun hT y hy ↦ (T.ls.keep y (hshY y (.inl (.inl ⟨hT, hT, .inr (.inl hy)⟩)))).1) x).trans (hsh2 x)
  exact
    { rsp := T.ls.rsp, df := T.ls.df, rbx := T.rbx, sums := N.total ▸ T.sums, kept := hkept
      same := fun x hn ↦ by
        rw [not_or, not_or, not_or, not_or] at hn
        have hm : (st.data.dmem.get? x).isSome := by
          cases h : st.data.dmem.get? x with
          | none => rw [h] at hn; exact absurd rfl hn.2.2.1
          | some _ => rfl
        have hP : Plain c σ st.data x := ⟨hm, hn.2.1, hn.1⟩
        exact (T.ls.keep x ⟨hP, hn.2.2.2.1⟩).1.trans (hv2 x hP hn.2.2.2.2)
      frame := fun j hj ho ↦ (T.ls.frame j hj fun ab hab ↦ ho ab (List.mem_append_right _ hab)).trans
        ((N.frame j hj fun ab hab ↦ ho ab ((by decide : ∀ ab ∈ [(0, 16), (48, 52), (80, 88)], ab ∈ phDr) ab hab)).trans
          (S.ls.frame j hj fun ab hab ↦ ho ab (List.mem_append_left _ (List.mem_append_left _ hab))))
      own := hown
      live := fun b hb hg ↦ T.live b (N.live b (hl01 b hb)) (hSl b hb) hg
      threads := hthr
      hole := (S.ls.hole.trans N.hole).trans T.ls.hole
      zLive := T.zLive
      zFrom := fun x hx ↦ by
        obtain ⟨h1, h2⟩ := T.zOff x hx
        obtain ⟨h3, h4, -⟩ := T.ls.live_byte T.zLive hx
        refine ⟨?_, h4, h3, fun h ↦ h1 (S0.shX x ((hsh3 x).mp h))⟩
        by_contra hn
        rw [not_or] at hn
        refine h1 ⟨?_, hn.1, h2⟩
        cases h : st.data.dmem.get? x with
        | none => rw [h] at hn; exact absurd rfl hn.2
        | some _ => rfl
      head := hhead
      since := fun hT ↦ by
        have p0 := (S0.head.pool hT).pool
        have p3 := (hhead.pool hT).pool
        refine .of_agree (fun x hn hm ↦ hkept x (fun h ↦ hn (h.imp (fun h ↦ .inl h) fun h ↦ ⟨_, List.mem_singleton.mpr rfl, h⟩)) hm)
          (fun x hx ↦ (hown x hx).elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inl h)))
            fun h ↦ .inr ⟨_, List.mem_singleton.mpr rfl, h⟩)
          (fun w hw x hx ↦ .inl (.inr (.inr ⟨w, hw, hx⟩))) hthr p0.2.2.2.2.2.2.2.2.2.2.1 (fun x hx ↦ ?_) fun x ⟨i, h0, hi, hx⟩ ↦ ?_
        rotate_left
        · -- a worker's `WORKER_ID`: the caller's byte, off the groups' block, kept by the start, the dispatch and the tail
          rw [(S0.head.tls i hi).2.2.2.2.1] at hx
          have hw : ThreadWord c.X.tbs i x := .inl hx
          have hX := S0.wordX i hi x hw
          obtain ⟨hne, hnp⟩ := S0.idOff x ⟨i, h0, hi, hx⟩
          have harr1 : 2 ≤ c.X.T → ∀ y, InRange c.X.wp (workerBytes * c.X.T) y → s1.data.dmem.get? y = st.data.dmem.get? y :=
            fun hT y hy ↦ (S.ls.keep y (S0.shX y (.inl (.inl ⟨hT, hT, .inr (.inl hy)⟩)))).1
          have hnl : ∀ j < c.X.T, ¬ InRange (lineBlock (lines' j)).1 (lineBlock (lines' j)).2 x := fun j hj hin ↦ by
            by_cases hpos : 0 < (lines' j).2
            · exact (S0.head.tls i hi).2.2.2.2.2.2 x (.inr hw) _ ((S0.head.tls j hj).2.1 hpos) hin
            · unfold InRange lineBlock at hin
              simp only [show (lines' j).2 = 0 by omega, Nat.mul_zero] at hin
              omega
          exact (T.ls.keep x ⟨hX, fun h ↦ ((H.gOff x h).2.1 i hi).2 hw⟩).1.trans
            ((N.same x hX hne (fun h ↦ hnp ((poolMem_congr_of harr1 x).mp h)) hnl).trans (S.ls.keep x hX).1)
        rcases hx with hx | hx
        · obtain ⟨j, hj, rfl⟩ := Skip.eq_add_of_inRange hx
          exact (WordAt.byte p3.2.2.2.2.2.2.2.1 hj).trans (WordAt.byte p0.2.2.2.2.2.2.2.1 hj).symm
        · have hs : c.X.Shared lines' st.data.dmem x := .inl (.inl ⟨hT, hT, .inr (.inl hx)⟩)
          exact (T.ls.keep x (hshY x hs)).1.trans ((N.arr hT x hx).trans (S.ls.keep x (S0.shX x hs)).1) }

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
