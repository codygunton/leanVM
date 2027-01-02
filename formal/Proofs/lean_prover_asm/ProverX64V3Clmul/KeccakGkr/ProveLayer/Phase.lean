module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Tail
public import ProverAsm.Model.KeccakGkr.Callees.Equiv
public import ProverAsm.Runtime.BarFix
import ProverAsm.Heavy

/-!
# The skip phase of `prove_layer` (x86-64)

`tail_run`: from the end of `skip_sums`' dispatch (`2689`) to the first directive after the phase (`2952`), for any
slots and any words of the frame that they need (`TailWords`), so for the pool's path too.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Field.Powers ProverAsm.FieldE
open ProverX64V3Clmul.DispKit hiding wBytes
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip

@[expose] public section

/-- The frame's ranges written from `2689` to `2952`. -/
abbrev tlDr : List (Nat × Nat) := pyDr ++ [(0, 16), (5328, 5352)] ++ ixDr

/-- The caller's bytes but the group weights' block, which the phase frees. -/
def OffG (X : BitVec 64 → Prop) (G : BitVec 64) (gb : Nat) (q : BitVec 64) : Prop := X q ∧ ¬ InRange G gb q

/-- **The machine's words that the phase reads after the dispatch**: the point `s`, the binary points' sums `bin`, the
group weights' `Vec`; the constants of `powers` and `mixed_points`. -/
structure TailWords [Kraken.Labels] (c : DispCtx) (X : BitVec 64 → Prop) (G : BitVec 64) (gcap : Nat) (s : F192) (bin : ℕ → F192)
    (σ : RtState) (d : DataMem) : Prop where
  evalC : EvalConsts (OffG X G (24 * gcap)) d
  idxC : IndexConsts (OffG X G (24 * gcap)) d
  sAt : F192At d (c.base + BitVec.ofNat 64 2000) s
  binAt : ∀ q < 16, F192At d (c.base + BitVec.ofNat 64 (4944 + 24 * q)) (bin q)
  gcapW : WordAt d (c.base + BitVec.ofNat 64 2448) 8 gcap
  gptrW : WordAt d (c.base + BitVec.ofNat 64 2456) 8 G.toNat
  gcap0 : 0 < gcap ∧ gcap < 2 ^ 58
  gLive : (G, 24 * gcap) ∈ σ.live
  gX : ∀ q, InRange G (24 * gcap) q → X q

/-- **The ternary points' sums at `Z`**: the mixed points' from the totals `v`, the binary ones `bin`. -/
def SumsAt (d : DataMem) (Z : BitVec 64) (s : F192) (v : ℕ → ℕ → BitVec 64) (bin : ℕ → F192) : Prop :=
  (∀ j < 65, ∃ e, F192At d (Z + BitVec.ofNat 64 (24 * mixP j)) e ∧ e.toE = evV s (v j)) ∧
    ∀ q < 16, F192At d (Z + BitVec.ofNat 64 (24 * binP q)) (bin q)

/-- **The phase's end** from the dispatch's end `m0`. -/
structure TailOut [Kraken.Labels] (c : DispCtx) (X : BitVec 64 → Prop) (G : BitVec 64) (gcap : Nat) (Sl : List (BitVec 64 × Nat))
    (s : F192) (v : ℕ → ℕ → BitVec 64) (bin : ℕ → F192) (σ : RtState) (m0 : MachineData) (Z : BitVec 64) (σ' : RtState)
    (m : MachineData) : Prop where
  ls : LSt c 16 (OffG X G (24 * gcap)) tlDr m0 σ' m
  sums : SumsAt m.dmem Z s v bin
  rbx : reg m .rbx = Z
  zLive : (Z, 1944) ∈ σ'.live
  zOff : ∀ q, InRange Z 1944 q → ¬ X q ∧ ¬ skipK.Stk c q
  live : ∀ x ∈ σ.live, x ∉ Sl → x ≠ (G, 24 * gcap) → x ∈ σ'.live
  back : ∀ x ∈ σ'.live, x ∈ σ.live ∨ ∀ q, InRange x.1 x.2 q → ¬ X q ∧ ¬ skipK.Stk c q
  threads : SameThreads σ σ'

end

public section

section
variable [Kraken.Labels] {c : DispCtx} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {m0 m : MachineData} {σ : RtState}

theorem LSt.self {r : Nat} (h : LSt c r X dr m0 σ m) {X' : BitVec 64 → Prop} (hX : ∀ q, X' q → X q) {Ls : List (BitVec 64 × Nat)}
    (hl : ∀ x ∈ Ls, x ∈ σ.live) (ho : ∀ x ∈ Ls, ∀ q, InRange x.1 x.2 q → ¬ X' q ∧ ¬ skipK.Stk c q) :
    Hp c r X' Ls [(0, 16)] m σ m := by
  refine ⟨⟨h.fr, ?_, h.rsp, h.df, rfl, h.stk, h.rt, ?_, by simp, fun _ _ _ ↦ rfl, HoleKept.refl _⟩, hl, fun x hx q hq ↦ (ho x hx q hq).1⟩
  · rintro q (hq | ⟨x, hx, hq⟩)
    · exact h.off q (hX q hq)
    · exact (ho x hx q hq).2
  · rintro q (hq | ⟨x, hx, hq⟩)
    · exact ⟨rfl, (h.keep q (hX q hq)).2⟩
    · obtain ⟨h1, h2, -⟩ := h.live_byte (hl x hx) hq
      exact ⟨rfl, h1, h2⟩

omit [Kraken.Labels] in
theorem inRange_self {a : BitVec 64} {n : Nat} (h : 0 < n) : InRange a n a := by unfold InRange; simpa using h

/-- An element of the frame off the ranges is the start's. -/
theorem LSt.f192 {r : Nat} (h : LSt c r X dr m0 σ m) {o : Nat} {e : F192} (ho : o + 24 ≤ 74480)
    (hoff : ∀ i < 24, OffR dr (o + i)) (hw : F192At m0.dmem (c.base + BitVec.ofNat 64 o) e) :
    F192At m.dmem (c.base + BitVec.ofNat 64 o) e :=
  f192_keep hw fun j hj ↦ by rw [add_add_ofNat]; exact h.frame _ (by omega) (hoff j hj)

theorem EvalConsts.keep {d d' : DataMem} (h : EvalConsts X d)
    (hk : ∀ q, InRange (addrOf oneLabel) 4 q ∨ InRange (addrOf spillLabel) 16 q → d'.get? q = d.get? q) : EvalConsts X d' :=
  ⟨h.oneX, h.spillX, h.oneNw, h.spillNw, fun i hi ↦ (hk _ (.inl (inRange_of_lt _ hi))).trans (h.oneB i hi),
    fun i hi ↦ (hk _ (.inr (inRange_of_lt _ hi))).trans (h.spillB i hi), h.spill16⟩

theorem IndexConsts.keep {d d' : DataMem} (h : IndexConsts X d)
    (hk : ∀ q, InRange (addrOf lowLbl) 144 q ∨ InRange (addrOf higLbl) 64 q → d'.get? q = d.get? q) : IndexConsts X d' :=
  ⟨h.highX, h.lowX, h.highNw, h.lowNw, fun i hi ↦ (h.high i hi).of_agree fun j hj ↦ hk _ (.inl (by
      have : highW.length = 18 := rfl
      rw [add_add_ofNat]; exact inRange_of_lt _ (by omega))),
    fun i hi ↦ (h.low i hi).of_agree fun j hj ↦ hk _ (.inr (by
      have : lowW.length = 8 := rfl
      rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)))⟩

end

section
variable [Host] {k kn kp : Nat} {c : DispCtx} {X : BitVec 64 → Prop} {σ : RtState}

/-- Two stretches, the kept bytes fewer. -/
theorem LSt.then {dr : List (Nat × Nat)} {m0 m : MachineData} {r r' : Nat} {X' Y : BitVec 64 → Prop} {dr' dr'' : List (Nat × Nat)} {m' : MachineData} {σ' : RtState}
    (h : LSt c r X dr m0 σ m) (h' : LSt c r' X' dr' m σ' m') (h1 : ∀ q, Y q → X q) (h2 : ∀ q, Y q → X' q)
    (h3 : ∀ ab ∈ dr, ab ∈ dr'') (h4 : ∀ ab ∈ dr', ab ∈ dr'') : LSt c r' Y dr'' m0 σ' m' :=
  ((h.sub h1).trans (h'.sub h2)).mono_dr fun ab hab ↦ (List.mem_append.mp hab).elim (h3 ab) (h4 ab)

/-- **From the dispatch's end to the end of the skip phase** (`2689` to `2952`), or a refused allocation. -/
theorem tail_run (hp : Placed code k) (hpn : Placed PolyEvalNew.code kn)
    (hpp : Placed ProverX64V3Clmul.Field.FieldPowers.code kp) {Sp : Nat} (hSp : Sp + 6760 ≤ c.S)
    (hmal : MallocSpec c.rt Sp) (hca : CallocSpec c.rt Sp) (hfree : FreeSpec c.rt Sp) (hset : MemsetSpec c.rt Sp)
    (hmove : MemmoveSpec c.rt Sp) (hmc : MemcpySpec c.rt Sp)
    {pl : ℕ → Option Place} {tv : ℕ → ℕ → ℕ → BitVec 64} {p G : BitVec 64} {T gcap : Nat} (hT1 : 1 ≤ T) (hT64 : T < 2 ^ 57)
    {s : F192} {bin : ℕ → F192} {dr : List (Nat × Nat)} {m0 : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 2689))
    (H0 : Hp c 16 X (mBlocks pl 0 T ++ [(p, 128 * T)]) dr m0 σ st.data)
    (hnd : (mBlocks pl 0 T ++ [(p, 128 * T)]).Nodup)
    (hs : ∀ j < T, MSlot st.data.dmem (p + BitVec.ofNat 64 (128 * j)) (pl j) (tv j))
    (h112 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 112) 8 T)
    (h176 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 176) 8 (128 * T))
    (h208 : WordAt st.data.dmem (c.base + BitVec.ofNat 64 208) 8 p.toNat)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 T) (h13 : reg st.data .r13 = p)
    (W : TailWords c X G gcap s bin σ st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ StageStop (layerStage k) st st' ∨ (st'.pc = Host.addrOf (k + 2952) ∧ ∃ Z σ',
      TailOut c X G gcap (mBlocks pl 0 T ++ [(p, 128 * T)]) s (mTotal pl tv 0 T fun _ _ ↦ 0#64) bin σ st.data Z σ' st'.data)) st := by
  have hSi : Sp + 8 ≤ c.S := by omega
  have hgc := W.gcap0
  have hX1 : ∀ q, OffG X G (24 * gcap) q → X q := fun q h ↦ h.1
  have hgpos : 0 < 24 * gcap := by omega
  have hGn : (G, 24 * gcap) ∉ mBlocks pl 0 T ++ [(p, 128 * T)] := fun h ↦ H0.offX _ h G (inRange_self hgpos) (W.gX _ (inRange_self hgpos))
  have hGs : ∀ q, InRange G (24 * gcap) q → ¬ skipK.Stk c q := fun q hq ↦ H0.ls.off q (.inl (W.gX q hq))
  -- the merge
  refine Eventually.bind (eventually_reaches (pay_run hp hSi hca hfree hT1 hT64 hpc H0 hnd hs h112 h176 h208 h12 h13)) fun st1 ⟨h1, z1⟩ ↦ ?_
  rcases h1 with h1 | ⟨pc1, Q, σ1, L1, ⟨Ql, Qo⟩, qa1, t1, l1, k1, Qn, r1⟩
  · exact .done _ (.inl h1)
  have hG1 : (G, 24 * gcap) ∈ σ1.live := l1 _ W.gLive hGn
  have Hp1 : Hp c 16 (OffG X G (24 * gcap)) [(Q, 3640), (G, 24 * gcap)] [(0, 16)] st1.data σ1 st1.data :=
    L1.self hX1 (by simp [Ql, hG1]) (by
      intro x hx q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨fun h ↦ (Qo q hq).1 h.1, (Qo q hq).2⟩
      · exact ⟨fun h ↦ h.2 hq, hGs q hq⟩)
  have hk1 : ∀ q, OffG X G (24 * gcap) q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ (L1.keep q hq.1).1
  -- the tables
  refine Eventually.bind (eventually_reaches (table_run hp hpn hpp hSp hmal hset hmove hfree pc1 Hp1 (W.evalC.keep fun q hq ↦ hk1 q (hq.elim (W.evalC.oneX q) (W.evalC.spillX q)))
    (L1.f192 (by decide) (fun i hi ab hab ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega) W.sAt))) fun st2 ⟨h2, z2⟩ ↦ ?_
  rcases h2 with h2 | ⟨pc2, B, σ2, H2, lv2, Bo, t2, w28, w36, w44, tab2, r2⟩
  · exact .done _ (.inl (layer_up h2 z1))
  have Bl : (B, 344064) ∈ σ2.live := by rw [lv2]; exact List.mem_cons_self
  have ho2 : ∀ x ∈ [(Q, 3640), (G, 24 * gcap), (B, 344064)], ∀ q, InRange x.1 x.2 q →
      ¬ OffG X G (24 * gcap) q ∧ ¬ skipK.Stk c q := by
    intro x hx q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨fun h ↦ (Qo q hq).1 h.1, (Qo q hq).2⟩
    · exact ⟨fun h ↦ h.2 hq, hGs q hq⟩
    · exact ⟨fun h ↦ (Bo q hq).1 (.inl h), (Bo q hq).2⟩
  have Hp2 : Hp c 16 (OffG X G (24 * gcap)) [(Q, 3640), (G, 24 * gcap), (B, 344064)] [(0, 16)] st2.data σ2 st2.data :=
    H2.ls.self (fun q h ↦ .inl h) (by simp [lv2, Ql, hG1]) ho2
  have hk2 : ∀ q, OffG X G (24 * gcap) q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦ (H2.ls.keep q (.inl hq)).1
  -- the buffer and the indices
  refine Eventually.bind (eventually_reaches (idx_run hp hSi hca hSi hmc pc2 Hp2 (W.idxC.keep fun q hq ↦ (hk2 q (hq.elim (W.idxC.highX q) (W.idxC.lowX q))).trans
      (hk1 q (hq.elim (W.idxC.highX q) (W.idxC.lowX q)))) w36 w44 (r2.trans r1))) fun st3 ⟨h3, _⟩ ↦ ?_
  rcases h3 with h3 | ⟨pc3, Z, σ3, H3, lv3, Zo, t3, wi, w48, w80, r9, rdx, rsi, r13, rbx⟩
  · exact .done _ (.inl (layer_up h3 (z1.trans z2)))
  have Zl : (Z, 1944) ∈ σ3.live := by rw [lv3]; exact List.mem_cons_self
  have hZo : ∀ q, InRange Z 1944 q → ¬ XL (OffG X G (24 * gcap)) [(Q, 3640), (G, 24 * gcap), (B, 344064)] q ∧ ¬ skipK.Stk c q :=
    fun q hq ↦ ⟨(Zo q hq).1, (Zo q hq).2.1⟩
  have hin3 : ∀ {x : BitVec 64 × Nat}, x ∈ [(Q, 3640), (G, 24 * gcap), (B, 344064)] → ∀ q, InRange x.1 x.2 q →
      XL (OffG X G (24 * gcap)) [(Q, 3640), (G, 24 * gcap), (B, 344064)] q := fun hx q hq ↦ .inr ⟨_, hx, hq⟩
  have qa2 : QAt st2.data.dmem Q (mTotal pl tv 0 T fun _ _ ↦ 0#64) :=
    qa1.keep fun q hq ↦ (H2.ls.keep q (.inr ⟨(Q, 3640), by simp, hq⟩)).1
  have H3s := H3.rebase
  -- the values
  refine Eventually.bind (look_loop hp (hin3 (x := (B, 344064)) (by simp)) (H3.ls.live (H3.live (B, 344064) (by simp))).2.1
    (tab2.keep fun q hq ↦ (H3.ls.keep q (hin3 (x := (B, 344064)) (by simp) q hq)).1) (hin3 (x := (Q, 3640)) (by simp))
    (H3.ls.live (H3.live (Q, 3640) (by simp))).2.1 (qa2.keep fun q hq ↦ (H3.ls.keep q (hin3 (x := (Q, 3640)) (by simp) q hq)).1)
    Zl hZo wi w48 64 (i := 0) rfl pc3 H3s.ls (fun j hj ↦ (Nat.not_lt_zero j hj).elim) r9 rdx rsi r13 rbx)
    fun st4 ⟨pc4, L4, ev4, r4, b4⟩ ↦ ?_
  have L14 : LSt c 16 (OffG X G (24 * gcap)) tlDr st.data σ3 st4.data :=
    (((L1.then H2.ls hX1 (fun q h ↦ .inl h) (dr'' := tlDr) (by simp) (by simp)).then H3.ls (fun _ h ↦ h) (fun q h ↦ .inl h)
      (dr'' := tlDr) (fun _ h ↦ h) (by simp)).then L4 (fun _ h ↦ h) (fun q h ↦ .inl h) (dr'' := tlDr) (fun _ h ↦ h) (by simp))
  have hoffR : ∀ {o : Nat}, 208 ≤ o → o < 5328 → OffR tlDr o := fun h1 h2 ab hab ↦ by
    have := (by decide : ∀ ab ∈ tlDr, ab.2 ≤ 208 ∨ 5328 ≤ ab.1) ab hab
    omega
  refine Eventually.bind (bin_run hp pc4 L4 Zl hZo (fun q hq ↦ L14.f192 (by omega) (fun i hi ↦ hoffR (by omega) (by omega))
    (W.binAt q hq)) b4) fun st5 ⟨pc5, L5, bn5, mx5, r5, b5⟩ ↦ ?_
  have L15 : LSt c 16 (OffG X G (24 * gcap)) tlDr st.data σ3 st5.data :=
    ((L1.then H2.ls hX1 (fun q h ↦ .inl h) (dr'' := tlDr) (by simp) (by simp)).then H3.ls (fun _ h ↦ h) (fun q h ↦ .inl h)
      (dr'' := tlDr) (fun _ h ↦ h) (by simp)).then L5 (fun _ h ↦ h) (fun q h ↦ .inl h) (dr'' := tlDr) (fun _ h ↦ h) (by simp)
  have hf5 : ∀ {o a : Nat}, 16 ≤ o → o + 8 ≤ 74480 → WordAt st3.data.dmem (c.base + BitVec.ofNat 64 o) 8 a →
      WordAt st5.data.dmem (c.base + BitVec.ofNat 64 o) 8 a := fun h1 h2 h ↦
    L5.word h2 (fun i hi ab hab ↦ by rw [List.mem_singleton] at hab; subst hab; simp only; omega) h
  have w28' : WordAt st5.data.dmem (c.base + BitVec.ofNat 64 5328) 8 56 := hf5 (by decide) (by decide)
    (H3.ls.word (by decide) (fun i hi ab hab ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega) w28)
  have H5 : Hp c 16 (OffG X G (24 * gcap)) [(Q, 3640), (G, 24 * gcap), (B, 344064)] [(0, 16)] st3.data σ3 st5.data :=
    ⟨L5, H3.live, H3.offX⟩
  -- the three blocks are not one
  have hQG : (Q, 3640) ≠ (G, 24 * gcap) := fun h ↦ by
    have h1 := (Prod.mk.inj h).1
    exact (Qo Q (inRange_self (Nat.succ_pos _))).1 (W.gX _ (h1 ▸ inRange_self hgpos))
  have hBQ : (Q, 3640) ≠ (B, 344064) := fun h ↦ by have := (Prod.mk.inj h).2; omega
  have hGB : (G, 24 * gcap) ≠ (B, 344064) := fun h ↦ by
    have h1 := (Prod.mk.inj h).1
    exact (Bo B (inRange_self (Nat.succ_pos _))).1 (.inr ⟨(G, 24 * gcap), by simp, h1 ▸ inRange_self hgpos⟩)
  refine Eventually.bind (fr_one (Ls' := [(Q, 3640), (G, 24 * gcap)]) hp hSi hfree okTC_run (by decide) pc5 H5
    (b := (B, 344064)) (by simp) (by simp [hBQ, hGB]) w28' (by decide) (by decide) (hf5 (by decide) (by decide) w80))
    fun st6 ⟨pc6, σ6, A6, r6⟩ ↦ ?_
  refine Eventually.bind (fr_tot (Ls' := [(G, 24 * gcap)]) hp hSi hfree pc6 A6.hp (b := (Q, 3640)) (by simp) (by simp [hQG.symm])
    ((r6 .r13 (by simp)).trans (r5.trans r4))) fun st7 ⟨pc7, σ7, A7, r7⟩ ↦ ?_
  have A67 := A6.trans A7
  have L17 : LSt c 16 (OffG X G (24 * gcap)) tlDr st.data σ7 st7.data :=
    L15.then A67.hp.ls (fun _ h ↦ h) (fun q h ↦ .inl h) (fun _ h ↦ h) (by simp)
  refine (fr_one (Ls' := []) hp hSi hfree okTE_run (by decide) pc7 A7.hp (b := (G, 24 * gcap)) (by simp) (by simp)
    (L17.word (by decide) (fun i hi ↦ hoffR (by omega) (by omega)) W.gcapW) hgc.1 (by omega)
    (L17.word (by decide) (fun i hi ↦ hoffR (by omega) (by omega)) W.gptrW)).mono fun st8 ⟨pc8, σ8, A8, r8⟩ ↦ .inr ⟨pc8, Z, σ8, ?_⟩
  have A := A67.trans A8
  have hZn : (Z, 1944) ∉ [(Q, 3640), (G, 24 * gcap), (B, 344064)] := fun h ↦
    (hZo Z (inRange_self (Nat.succ_pos _))).1 (.inr ⟨_, h, inRange_self (Nat.succ_pos _)⟩)
  have hZc : ∀ q, InRange Z 1944 q → st8.data.dmem.get? q = st5.data.dmem.get? q :=
    A.cont (Z, 1944) Zl hZn fun q hq ↦ (hZo q hq).2
  have hZe : ∀ {a : Nat} {e : F192}, a < 81 → F192At st5.data.dmem (Z + BitVec.ofNat 64 (24 * a)) e →
      F192At st8.data.dmem (Z + BitVec.ofNat 64 (24 * a)) e := fun ha h ↦
    f192_keep h fun j hj ↦ hZc _ (by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega))
  have hlv3 : ∀ x ∈ σ1.live, x ∈ σ3.live := fun x hx ↦ by
    rw [lv3, lv2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have hXL : ∀ q, X q → XL (OffG X G (24 * gcap)) [(Q, 3640), (G, 24 * gcap), (B, 344064)] q := fun q h ↦ by
    by_cases hg : InRange G (24 * gcap) q
    · exact .inr ⟨(G, 24 * gcap), by simp, hg⟩
    · exact .inl ⟨h, hg⟩
  exact
    { ls := L15.then A.hp.ls (fun _ h ↦ h) (fun q h ↦ .inl h) (fun _ h ↦ h) (by simp)
      sums := ⟨fun j hj ↦ by
        obtain ⟨e, h1, h2⟩ := ev4 j hj
        exact ⟨e, hZe (mixP_lt j hj) (mx5 j hj e h1), h2⟩, fun q hq ↦ hZe (binP_lt q hq) (bn5 q hq)⟩
      rbx := (r8 .rbx (by simp)).trans (r7.trans ((r6 .rbx (by simp)).trans b5))
      zLive := A.live _ Zl hZn
      zOff := fun q hq ↦ ⟨fun h ↦ (hZo q hq).1 (hXL q h), (hZo q hq).2⟩
      live := fun x hx hn hg ↦ by
        have hx1 := l1 x hx hn
        refine A.live x (hlv3 x hx1) fun h ↦ ?_
        have hpos : 0 < x.2 := (H0.ls.rt.2.1.2.2 x hx).2.2.2.2.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact Qn Q (inRange_self (Nat.succ_pos _)) _ hx (inRange_self (Nat.succ_pos _))
        · exact hg rfl
        · have hd := H2.ls.rt.2.1.2.1
          unfold LiveDisjoint at hd
          rw [lv2] at hd
          have := (List.pairwise_cons.mp hd).1 _ hx1
          unfold Apart at this
          simp only at this; omega
      back := fun x hx ↦ by
        have h := A.back x hx
        rw [lv3, lv2] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact .inr fun q hq ↦ ⟨fun h ↦ (hZo q hq).1 (hXL q h), (hZo q hq).2⟩
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr fun q hq ↦ ⟨fun h ↦ (Bo q hq).1 (by
              by_cases hg : InRange G (24 * gcap) q
              · exact .inr ⟨(G, 24 * gcap), by simp, hg⟩
              · exact .inl ⟨h, hg⟩), (Bo q hq).2⟩
          · rcases k1 x h with rfl | h
            · exact .inr fun q hq ↦ Qo q hq
            · exact .inl h
      threads := ⟨A.th.1.trans (t3.1.trans (t2.1.trans t1.1)), A.th.2.trans (t3.2.trans (t2.2.trans t1.2))⟩ }

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
