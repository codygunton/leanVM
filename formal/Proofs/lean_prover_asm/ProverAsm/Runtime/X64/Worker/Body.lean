module

public import ProverAsm.Runtime.X64.Worker.Calls

/-!
# A function of the start, cut by cut

A function entered at `m0` has a frame of `F` bytes below RSP and calls functions that take `B` more. Its walks run in
one environment (`bodyEnv`): region `0` the frame and the return address, then the thread's own ranges `ws`, then the
read-only ranges `rs`.

- `Ok.body`: a walk of the function to its leaves; `Moved` says which of the thread's bytes it left;
- `Moved.word`: a word that the leaf's writes miss (`misses`, checked on the leaf); `written`: a word that they put;
- `Back.word`: a word of the frame, or of `ws`, across a call; `ret_keep`: the return address of a call, the others
  having run.
-/

namespace ProverAsm.Runtime.Worker

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)

@[expose] public section

/-- The frame of a function entered at `m0`. -/
abbrev frameOf (m0 : MachineData) (F : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 F

/-- **The function's ranges**: `ws` the thread's own, off the stack that the function and its callees use, pairwise
apart; `rs` read-only; none empty, none wrapping around. -/
structure Ranges {X : Type} (H : Hand X) (M : BitVec 64 → Prop) (m0 : MachineData) (n : Nat)
    (ws rs : List (BitVec 64 × Nat)) : Prop where
  own : ∀ r ∈ ws, ∀ i < r.2, M (r.1 + BitVec.ofNat 64 i)
  off : ∀ r ∈ ws, ∀ i < r.2, ¬ scratchRet m0 n (r.1 + BitVec.ofNat 64 i)
  apart : ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  ro : ∀ r ∈ rs, ∀ i < r.2, H.ro (r.1 + BitVec.ofNat 64 i)
  wrap : ∀ r ∈ ws ++ rs, NoWrap r.1 r.2 ∧ 0 < r.2

/-- The environment of the function's walks from `m`. -/
def bodyEnv (m0 : MachineData) (F : Nat) (ws rs : List (BitVec 64 × Nat)) (vars : Nat → BitVec 64) (ret : BitVec 64)
    (m : MachineData) : Env :=
  { Env.ofMachine m ((frameOf m0 F, F + 8) :: (ws ++ rs)) vars ret with
    roRegions := List.range' (ws.length + 1) rs.length }

/-- The leaves' form: a call returns to `j`, and the writes are in writable regions. -/
def stopsAt (j : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ writesOk lf.S && match lf.stop with
    | .call _ i => i == j
    | .callAt _ _ => false
    | _ => true

/-- No write of the leaf touches the `n` bytes at offset `o` of region `r`. -/
def misses (S : SState) (r o n : Nat) : Bool :=
  S.mem.all fun w ↦ w.r != r || decide (w.off + w.n ≤ o) || decide (o + n ≤ w.off)

/-- The thread's bytes that the leaf `S` of a walk from `c` in `env` did not write are as at `c`. -/
def Moved {X : Type} (M : BitVec 64 → Prop) (env : Env) (S : SState) (c c' : OneThread X) : Prop :=
  ∀ q, M q → ¬ Written env S q → c'.st.data.dmem.get? q = c.st.data.dmem.get? q

end

public section

theorem frame_toNat {M : BitVec 64 → Prop} {m0 : MachineData} {F B : Nat} (hk : Stk M m0 (F + B)) :
    (frameOf m0 F).toNat = (rspOf m0).toNat - F := toNat_sub_of_le (by have := hk.le; omega)

theorem frame_own {M : BitVec 64 → Prop} {m0 : MachineData} {F B i : Nat} (hk : Stk M m0 (F + B)) (hi : i < F + 8) :
    M (frameOf m0 F + BitVec.ofNat 64 i) := by
  have h1 := hk.le
  have h2 := hk.top
  have hf := frame_toNat hk
  refine hk.own _ ?_
  rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
  omega

/-- The stack of a call from the function's body, its return address pushed at offset `o`. -/
theorem Stk.call {M : BitVec 64 → Prop} {m0 m : MachineData} {F B o : Nat} (hk : Stk M m0 (F + B))
    (hr : rspOf m = frameOf m0 F + BitVec.ofNat 64 o) (ho : o ≤ F) (hal : (F - o) % 16 = 0) : Stk M m (o + B) := by
  have h1 := hk.le
  have h2 := hk.top
  have h3 := hk.align
  have hf := frame_toNat hk
  have hn : (rspOf m).toNat = (rspOf m0).toNat - (F - o) := by rw [hr, toNat_add_of_lt (by omega)]; omega
  refine ⟨by omega, by omega, by omega, fun q hq ↦ hk.own q ?_⟩
  rw [scratchRet_iff (by omega) (by omega)] at hq
  rw [scratchRet_iff h1 h2]
  omega

section
variable {X : Type} [Kraken.Labels] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X}
  {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c c' : OneThread X}
  {F B : Nat} {m0 : MachineData} {ws rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}

omit [Kraken.Labels] in
/-- **The environment of a walk is well formed**, from a memory where the thread's bytes and the read-only ones are
mapped. -/
theorem body_wf_of {m : MachineData} (hmap : ∀ q, M q ∨ H.ro q → (m.dmem.get? q).isSome) (hsep : ∀ q, M q → ¬ H.ro q)
    (hk : Stk M m0 (F + B)) (hR : Ranges H M m0 (F + B) ws rs) : (bodyEnv m0 F ws rs vars ret m).WFRo := by
  have h1 := hk.le
  have h2 := hk.top
  have hf := frame_toNat hk
  have hfn : NoWrap (frameOf m0 F) (F + 8) := by unfold NoWrap; omega
  have hown : ∀ r ∈ (frameOf m0 F, F + 8) :: ws, NoWrap r.1 r.2 ∧ 0 < r.2 ∧ ∀ i < r.2, M (r.1 + BitVec.ofNat 64 i) :=
    fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hfn, Nat.succ_pos _, fun i hi ↦ frame_own hk hi⟩
      · obtain ⟨h3, h4⟩ := hR.wrap r (List.mem_append_left _ hr)
        exact ⟨h3, h4, hR.own r hr⟩
  refine wfRo_split ((frameOf m0 F, F + 8) :: ws) rs rfl rfl (fun r hr ↦ ?_)
    (List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hR.apart⟩) fun w hw r hr ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨h3, -, h5⟩ := hown r hr
      exact ⟨fun i hi ↦ hmap _ (.inl (h5 i hi)), h3⟩
    · exact ⟨fun i hi ↦ hmap _ (.inr (hR.ro r hr i hi)), (hR.wrap r (List.mem_append_right _ hr)).1⟩
  · obtain ⟨h3, h4⟩ := hR.wrap r (List.mem_append_left _ hr)
    refine (apart_of_off h4 (Nat.succ_pos _) h3 hfn fun i hi hq ↦ hR.off r hr i hi ?_).symm
    rw [Sym.inRange_iff hfn] at hq
    rw [scratchRet_iff h1 h2]
    omega
  · obtain ⟨h3, h4, h5⟩ := hown w hw
    obtain ⟨h6, h7⟩ := hR.wrap r (List.mem_append_right _ hr)
    refine apart_of_off h4 h7 h3 h6 fun i hi hq ↦ ?_
    obtain ⟨j, hj, hp⟩ := inRange_off hq
    exact hsep _ (h5 i hi) (hp ▸ hR.ro r hr j hj)

/-- The environment of a walk from a cut is well formed. -/
theorem body_wf (hs : Setting rt Pk H I M0) (h : Ok rt Pk H I M0 σ1 d1 M K c) (hk : Stk M m0 (F + B))
    (hR : Ranges H M m0 (F + B) ws rs) : (bodyEnv m0 F ws rs vars ret c.st.data).WFRo :=
  body_wf_of (fun q hq ↦ (h.mem q (hq.imp id .inl)).1) (fun q hq ↦ (hs.ro q (h.sub q hq)).1) hk hR

/-- **A word that the leaf's writes miss** is kept. -/
theorem Moved.word {env : Env} {S : SState} {m : MachineData} (h : Moved M env S c c') (hm : Match env S m)
    (hwf : env.WFRo) {r o n v : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (ho : o + n ≤ sz)
    (hS : misses S r o n = true) (hO : writesOk S = true) (hM : ∀ i < n, M (b + BitVec.ofNat 64 (o + i)))
    (hw : WordAt c.st.data.dmem (b + BitVec.ofNat 64 o) n v) :
    WordAt c'.st.data.dmem (b + BitVec.ofNat 64 o) n v := by
  have hbn : b.toNat + sz ≤ 2 ^ 64 := hwf.noWrap r b sz hb
  refine hw.of_agree fun i hi ↦ ?_
  rw [addr_add]
  refine h _ (hM i hi) fun ⟨w, hw', b', sz', hb', h1, h2⟩ ↦ ?_
  have hn : (b + BitVec.ofNat 64 (o + i)).toNat = b.toNat + (o + i) := toNat_add_of_lt (by omega)
  rw [hn] at h1 h2
  have h3 := List.all_eq_true.mp hS w hw'
  have h4 := List.all_eq_true.mp hO w hw'
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h3
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true, decide_eq_true_eq] at h4
  obtain ⟨h4, n', hn', h5⟩ := h4
  obtain ⟨b2, hb2⟩ := hm.regions _ _ hn'
  rw [hb'] at hb2
  cases hb2
  by_cases hr : w.r = r
  · subst hr
    rw [hb] at hb'
    cases hb'
    rcases h3 with (h3 | h3) | h3
    · exact h3 rfl
    · omega
    · omega
  · have h6 : w.r ∉ env.roRegions := fun h' ↦ by
      rw [← hm.roRegions] at h'
      simp [h'] at h4
    have h7 := hwf.disjointOf w.r r b' b sz' sz h6 hr hb' hb
    omega

/-- **A word that a leaf put** in a range of the thread's. -/
theorem written {env : Env} {S : SState} {s : MachineState} (hm : Match env S s.data) (ha : After M s c') {r o n : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (ho : o + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i)) (hv : (v.eval env).toNat < 256 ^ n)
    (hM : ∀ i < n, M (b + BitVec.ofNat 64 (o + i))) :
    WordAt c'.st.data.dmem (b + BitVec.ofNat 64 o) n (v.eval env).toNat :=
  ha.word (word_written hm hb ho hw hv) fun i hi ↦ by
    rw [addr_add]
    exact hM i hi

/-- A register after a walk. -/
theorem After.reg {env : Env} {S : SState} {s : MachineState} (ha : After M s c') (hm : Match env S s.data) {r : Reg64}
    {v : Sym} (hv : S.reg r = some v) : NativeRustcX64.reg c'.st.data r = v.eval env := by
  show c'.st.data.regs.get64 r = _
  rw [ha.regs]
  exact hm.regs r v hv

omit [Kraken.Labels] in
/-- **A word across a call**: off the callee's stack. -/
theorem Back.word {S n v : Nat} {m : MachineData} {st : MachineState} {a : BitVec 64} (h : Back M S m st)
    (hw : WordAt m.dmem a n v) (hM : ∀ i < n, M (a + BitVec.ofNat 64 i))
    (ho : ∀ i < n, ¬ scratch m S (a + BitVec.ofNat 64 i)) : WordAt st.data.dmem a n v :=
  hw.of_agree fun i hi ↦ h.same _ (hM i hi) (ho i hi)

omit [Kraken.Labels] in
/-- The frame above a call's RSP is off the callee's stack. -/
theorem frame_off {m : MachineData} (hk : Stk M m0 (F + B)) {o i S : Nat}
    (hr : rspOf m = frameOf m0 F + BitVec.ofNat 64 o) (ho : o ≤ i) (hi : i < F + 8) (hS : S ≤ o + B) :
    ¬ scratch m S (frameOf m0 F + BitVec.ofNat 64 i) := by
  have h1 := hk.le
  have h2 := hk.top
  have hf := frame_toNat hk
  have hr' : (rspOf m).toNat = (frameOf m0 F).toNat + o := by rw [hr, toNat_add_of_lt (by omega)]
  rw [scratch_iff (by omega), toNat_add_of_lt (by omega)]
  omega

/-- The return address of a call, the other threads having run. -/
theorem ret_keep {s : MachineState} (h : Ok rt Pk H I M0 σ1 d1 M K c') (ha : After M s c')
    (hM : ∀ i < 8, M (rspOf s.data + BitVec.ofNat 64 i)) : retOf c'.st.data = retOf s.data := by
  have hr : rspOf c'.st.data = rspOf s.data := by
    show c'.st.data.regs.get64 .rsp = _
    rw [ha.regs]
    rfl
  have hw : WordAt c'.st.data.dmem (rspOf s.data) 8 (wordOf c'.st.data.dmem (rspOf s.data) 8) :=
    wordAt_self fun i hi ↦ (h.mem _ (.inl (hM i hi))).1
  have hw' : WordAt s.data.dmem (rspOf s.data) 8 (wordOf c'.st.data.dmem (rspOf s.data) 8) :=
    hw.of_agree fun i hi ↦ (ha.mem _ (hM i hi)).symm
  rw [retOf_eq_word, retOf_eq_word, hr, word_of_wordAt hw, word_of_wordAt hw']

end

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c : OneThread X}
  {F B k : Nat} {tb : BitVec 64} {Post : OneThread X → Prop} {m0 : MachineData} {ws rs : List (BitVec 64 × Nat)}
  {vars : Nat → BitVec 64}

/-- **A walk of the function**, from directive `i` to its leaves; a call among them returns to `j`. -/
theorem Ok.body (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hk : Stk M m0 (F + B)) (hR : Ranges H M m0 (F + B) ws rs) {code : List Directive}
    (hp : NativeRustcX64.Placed code k) {jt : List (Nat × Nat)} {cs : List Nat} {i j : Nat} {S : SState}
    {lv : List Leaf} (hw : Sym.run code jt cs i S = some lv)
    (hlv : stopsAt j lv = true) (hpc : c.st.pc = Host.addrOf (k + i))
    (hm : Match (bodyEnv m0 F ws rs vars (Host.addrOf (k + j)).toBitVec c.st.data) S c.st.data)
    (cont : ∀ lf ∈ lv, ∀ s, lf.Holds (bodyEnv m0 F ws rs vars (Host.addrOf (k + j)).toBitVec c.st.data) k s →
      ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → After M s c' →
        Moved M (bodyEnv m0 F ws rs vars (Host.addrOf (k + j)).toBitVec c.st.data) lf.S c c' →
        Runs rt Pk tb H I J Post c') : Runs rt Pk tb H I J Post c := by
  rw [stopsAt, List.all_eq_true] at hlv
  refine h.walk hs hK hp hw (body_wf hs h hk hR) (fun lf hlf ↦ ?_) hpc hm rfl (fun r b n hb i' hi' ↦ ?_)
    (fun lf hlf ↦ ?_) fun lf hlf s hh hso c' hc' ha ↦ cont lf hlf s hh c' hc' ha fun q hq hw' ↦
      (ha.mem q hq).trans (hso q hw')
  · have := hlv lf hlf
    rw [Bool.and_eq_true] at this
    obtain ⟨cs, S, stop⟩ := lf
    cases stop with
    | call l i' =>
      have e : i' = j := beq_iff_eq.mp this.2
      subst e
      rfl
    | callAt t i' => exact absurd this.2 Bool.false_ne_true
    | _ => exact trivial
  · have hb : ((frameOf m0 F, F + 8) :: (ws ++ rs))[r]? = some (b, n) := hb
    rcases r with _ | r
    · cases hb
      exact ⟨.inl (frame_own hk hi'), fun _ ↦ frame_own hk hi'⟩
    · rw [List.getElem?_cons_succ] at hb
      by_cases hr : r < ws.length
      · rw [List.getElem?_append_left hr] at hb
        have := hR.own _ (List.mem_of_getElem? hb) i' hi'
        exact ⟨.inl this, fun _ ↦ this⟩
      · have hlt := (List.getElem?_eq_some_iff.mp hb).1
        rw [List.length_append] at hlt
        rw [List.getElem?_append_right (by omega)] at hb
        refine ⟨.inr (hR.ro _ (List.mem_of_getElem? hb) i' hi'), fun hr' ↦ absurd ?_ hr'⟩
        show r + 1 ∈ List.range' (ws.length + 1) rs.length
        rw [List.mem_range'_1]
        omega
  · have := hlv lf hlf
    rw [Bool.and_eq_true] at this
    exact this.1

end

end

end ProverAsm.Runtime.Worker
