module

public import ProverX64V3Clmul.Whir.RoundMsg.State
import all ProverX64V3Clmul.Whir.RoundMsg.State
import all ProverX64V3Clmul.Whir.RoundMsg.Edges
import all ProverX64V3Clmul.Whir.RoundMsg.Walks

/-!
# `round_msg_lsb`'s claim closure: a call of `adjacent_dots` (x86-64)

`dots_pre`: what `adjacent_dots` finds at a call for task `t`; `callD`: **the call**, from a walk's leaf to the cut at its return, with the task's sums named.
-/

namespace ProverX64V3Clmul.Whir.RoundMsg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums sumsByte sumsByte_eq F192sAt accW in_of noWrap_sub noH num_eq byteOf_inj)
open ProverAsm.Statement.Commit.X64 (InRegions)

set_option Elab.async false

public section

variable [Host] {E : MsgEnv} {F G : ℕ → F192} {S : Nat} {B : BitVec 64 → Prop} {e : DataMem} {tb : BitVec 64} {c : Claim} {m : MachineData}
  {k ka : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- The arguments of the call for task `t`, its sums at the offset `o` of the frame. -/
@[expose] def argsAt (E : MsgEnv) (tb : BitVec 64) (c : Claim) (m : MachineData) (t o : Nat) : DotsAt :=
  ⟨E.fp + BitVec.ofNat 64 (49152 * t), E.bp + BitVec.ofNat 64 (49152 * t), taskN E.n t, gJ E tb c m 17 + BitVec.ofNat 64 o⟩

/-- A task's elements are some of the array's. -/
theorem part (h : Hyp E F G S B e tb c m) {a : BitVec 64} (hr : (a, 24 * E.n) ∈ E.objs) {f : ℕ → F192} (hf : F192sAt e a E.n f) {d : MachineData}
    (hK : Keep (cl E F G S tb c m) d) {t : Nat} (ht : t < c.stop) : F192sAt d.dmem (a + BitVec.ofNat 64 (49152 * t)) (taskN E.n t) (fun i ↦ f (2048 * t + i)) ∧
      NoWrap (a + BitVec.ofNat 64 (49152 * t)) (24 * taskN E.n t) ∧ ∀ q, InRange (a + BitVec.ofNat 64 (49152 * t)) (24 * taskN E.n t) q → InRegions E.objs q := by
  have hn := h.nums
  have h1 := hn.2.2 t ht
  have hw : NoWrap a (24 * E.n) := h.msg.noWrap _ hr
  have hsub := noWrap_sub hw (show 49152 * t + 24 * taskN E.n t ≤ 24 * E.n by unfold taskN; omega) (show 0 < 24 * taskN E.n t by unfold taskN; omega)
  have hin : ∀ i < 24 * taskN E.n t, InRegions E.objs (a + BitVec.ofNat 64 (49152 * t) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ⟨_, hr, in_of hw (by unfold taskN at hi; omega)⟩
  refine ⟨fun j hj i hi ↦ ?_, hsub.1, fun q hq ↦ ?_⟩
  · have hq := hin (24 * j + i) (by omega)
    rw [hK.read h.good (.inl hq)]
    show m.dmem.get? _ = _
    rw [h.ent.reads _ (.inl hq), BitVec.add_assoc, ← BitVec.ofNat_add, show 49152 * t + (24 * j + i) = 24 * (2048 * t + j) + i by omega]
    exact hf _ (by unfold taskN at hj; omega) i hi
  · have := hin (q - (a + BitVec.ofNat 64 (49152 * t))).toNat hq
    rwa [BarFix.at_off] at this

/-- The machine at a call of `adjacent_dots` for task `t`. -/
structure AtDots (E : MsgEnv) (F G : ℕ → F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (t o : Nat) (d : MachineData) : Prop where
  rdi : reg d .rdi = gJ E tb c m 17 + BitVec.ofNat 64 o
  rsi : reg d .rsi = E.fp + BitVec.ofNat 64 (49152 * t)
  rdx : reg d .rdx = BitVec.ofNat 64 (taskN E.n t)
  rcx : reg d .rcx = E.bp + BitVec.ofNat 64 (49152 * t)
  r8 : reg d .r8 = BitVec.ofNat 64 (taskN E.n t)
  rsp : rspOf d = gJ E tb c m 17
  keep : Keep (cl E F G S tb c m) d
  kept : Kept m.dmem d.dmem

/-- The callee's stack is below the frame. -/
theorem below (h : Hyp E F G S B e tb c m) {d : MachineData} (hr : rspOf d = gJ E tb c m 17) : (gJ E tb c m 17).toNat + 400 = (rspOf m).toNat ∧ S ≤ (rspOf m).toNat ∧
    (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ (∀ q, scratchRet d 920 q ↔ (gJ E tb c m 17).toNat - 920 ≤ q.toNat ∧ q.toNat < (gJ E tb c m 17).toNat + 8) ∧
    (∀ q, scratch d 920 q ↔ (gJ E tb c m 17).toNat - 920 ≤ q.toNat ∧ q.toNat < (gJ E tb c m 17).toNat) ∧ ∀ q, scratchRet d 920 q → scratchRet m S q := by
  have hg := h.good
  have h1 : (gJ E tb c m 17).toNat + 400 = (rspOf m).toNat := hg.fb gJ_fixed
  have h2 : S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := hg.rsp
  have h3 := h.room
  have h4 : ∀ q, scratchRet d 920 q ↔ (gJ E tb c m 17).toNat - 920 ≤ q.toNat ∧ q.toNat < (gJ E tb c m 17).toNat + 8 := fun q ↦ by
    rw [KeccakGkr.scratchRet_iff (by rw [hr]; omega) (by rw [hr]; omega), hr]
  refine ⟨h1, h2.1, h2.2, h4, fun q ↦ by rw [KeccakGkr.scratch_iff (by rw [hr]; omega), hr], fun q hq ↦ ?_⟩
  rw [h4] at hq
  exact (hg.scrR q).2 (by show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8; omega)

/-- **What `adjacent_dots` finds.** -/
theorem dots_pre (h : Hyp E F G S B e tb c m) {t o : Nat} (ht : t < c.stop) (ho : 8 ≤ o ∧ o + 96 ≤ 352) {d : MachineData} (hd : AtDots E F G S tb c m t o d) :
    DotsPre (argsAt E tb c m t o) (fun i ↦ F (2048 * t + i)) (fun i ↦ G (2048 * t + i)) d ∧ (∀ q, dotsRd (argsAt E tb c m t o) d q → (cl E F G S tb c m).Rd q) ∧
      ∀ q, dotsWr (argsAt E tb c m t o) d q → (cl E F G S tb c m).Wr q := by
  have hg := h.good
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := below h hd.rsp
  have hr := h.room
  have f := part h (by simp [MsgEnv.objs]) h.msg.f hd.keep ht
  have b := part h (by simp [MsgEnv.objs]) h.msg.b hd.keep ht
  have one : (addrOf dotsOne, 8) ∈ E.objs := by simp [MsgEnv.objs]
  have hR : ∀ q, (argsAt E tb c m t o).R q → InRegions E.objs q := fun q hq ↦ hq.elim (f.2.2 q) fun hq ↦ hq.elim (b.2.2 q) fun hq ↦ ⟨_, one, hq⟩
  have hR' : ∀ q, (argsAt E tb c m t o).R q → (cl E F G S tb c m).R q := fun q hq ↦ .inl (hR q hq)
  have eo : (gJ E tb c m 17 + BitVec.ofNat 64 o).toNat = (gJ E tb c m 17).toNat + o := KeccakGkr.toNat_add_of_lt (by omega)
  have hout : ∀ q, InRange (gJ E tb c m 17 + BitVec.ofNat 64 o) 96 q → (gJ E tb c m 17).toNat + o ≤ q.toNat ∧ q.toNat < (gJ E tb c m 17).toNat + o + 96 := fun q hq ↦ by
    have := (Sym.inRange_iff (by rw [eo]; omega)).1 hq
    omega
  have houtS : ∀ q, InRange (gJ E tb c m 17 + BitVec.ofNat 64 o) 96 q → scratchRet m S q := fun q hq ↦ by
    have := hout q hq
    exact (hg.scrR q).2 (by show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat + 8; omega)
  have hmap : ∀ q, scratchRet m S q → (d.dmem.get? q).isSome := fun q hq ↦ hd.kept _ (LocalJob.mapped_at h.ent.stack.2.2 hq)
  refine ⟨{ rdi := hd.rdi, rsi := hd.rsi, rdx := hd.rdx, rcx := hd.rcx, r8 := hd.r8, f := f.1, b := b.1, fEnd := f.2.1, bEnd := b.2.1
            stack := ⟨by rw [hd.rsp]; show 920 ≤ _; omega, by rw [hd.rsp]; omega, fun i hi ↦ hmap _ (b6 _ (inRange_ofNat hi (by decide)))⟩
            rule := .of (by rw [hd.rsp]; have : (rspOf m).toNat % 16 = 8 := h.ent.align; omega) hd.keep.1
            one := ⟨h.msg.one.of_agree fun i hi ↦ by
              have hq : InRegions E.objs (addrOf dotsOne + BitVec.ofNat 64 i) := ⟨_, one, in_of (h.msg.noWrap _ one) hi⟩
              rw [hd.keep.read hg (.inl hq)]
              exact h.ent.reads _ (.inl hq), h.msg.noWrap _ one⟩
            out := ⟨fun i hi ↦ hmap _ (houtS _ (inRange_ofNat hi (by decide))), by show (gJ E tb c m 17 + BitVec.ofNat 64 o).toNat + 96 ≤ _; rw [eo]; omega⟩
            outApart := fun q hq ↦ ⟨fun hr ↦ (hg.read q (hR' q hr)).2 (houtS q hq), fun hs ↦ by rw [b4] at hs; have := hout q hq; omega⟩
            readApart := fun q hq hs ↦ (hg.read q (hR' q hq)).2 (b6 q hs) }, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · exact hq.elim (fun hq ↦ .inl (hR' q hq)) fun hq ↦ hq.elim (fun hq ↦ .inr (.inr (houtS q hq))) fun hq ↦ .inr (.inr (b6 q hq))
  · exact hq.elim (fun hq ↦ .inr (houtS q hq)) fun hq ↦ .inr (b6 q hq)

/-- `adjacent_dots`' label. -/
theorem dots_label (hka : Placed WhirAdjacentDots.code ka) : Kraken.label! dotsSym = Host.addrOf ka := 
  hka.label (show WhirAdjacentDots.code[0]? = some (.label dotsSym) by decide +kernel)

/-- **The call**: from a walk's leaf to the cut `C` at the return, the task's sums named from the ghost `80` on. -/
theorem callD (hdots : DotsRun) (hka : Placed WhirAdjacentDots.code ka) (h : Hyp E F G S B e tb c m) (hl : Lift tr (cl E F G S tb c m).Rd (cl E F G S tb c m).Wr) {t o : Nat}
    (ht : t < c.stop) (ho : o = 160 ∨ o = 256) {A' C : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 400 (cl E F G S tb c m).Out noH A' P g st) (hP : Pc E F G S tb c m g st.data) {T : SState} (hm : Match (A'.envAt k g st.data) T st1.data)
    (hpc : Stop.Ok (A'.envAt k g st.data) k st1 (.call dotsSym C.i)) {σ : List (Nat × Sym)} (hok : callOk2 σ [] (resW o) A' C 8 T dirtyF (outL o) [] = true)
    (hσ : σ.all (fun p ↦ decide (50 ≤ p.1)) = true) (hcov : (A'.dirty ++ dirtyF ++ outL o).all (covered σ (exOf [] (resW o)) A' C) = true)
    (hli : limC 400 A' dirtyF dirtyF = true) (hCs : C.rs.length ≤ 8) (hCa : C.aliases = []) (hCb : C.bounds = [])
    (hRA : Slots.regsC 400 A' [(5, 16), (20, 24), (21, 8), (22, 40), (23, 8), (24, 8)] [(26, 104)] = true) (hr0 : ∀ g, (A'.toCut.regions g)[0]? = some (g 17, 408))
    (hregs : T.reg .rdi = some (.ptr 0 o) ∧ T.reg .rsp = some (.ptr 0 0))
    (hrsi : reg st1.data .rsi = E.fp + BitVec.ofNat 64 (49152 * t)) (hrdx : reg st1.data .rdx = BitVec.ofNat 64 (taskN E.n t))
    (hrcx : reg st1.data .rcx = E.bp + BitVec.ofNat 64 (49152 * t)) (hr8 : reg st1.data .r8 = BitVec.ofNat 64 (taskN E.n t)) :
    Eventually tr (AtM k (cl E F G S tb c m) C fun g' d ↦ Pc E F G S tb c m g' d ∧ Acc g' 80 (taskU F G E.n t) ∧
      ∀ j, j < 80 → g' j = gOf σ (A'.envAt k g st.data) j) st1 := by
  have hg := h.good
  have hR := h.regs hP.low hRA
  have hww : writesWithin T dirtyF = true := by
    unfold callOk2 at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hK1 := (leafX hg hA hR hm hww hli).1 hP.keep
  have hk1 : Kept m.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have g17 : g 17 = gJ E tb c m 17 := hP.low 17 (by decide)
  have hbase : ∀ n : Nat, (Sym.ptr 0 n).eval (A'.envAt k g st.data) = gJ E tb c m 17 + BitVec.ofNat 64 n := fun n ↦ by
    show (A'.envAt k g st.data).base 0 + BitVec.ofInt 64 (n : Int) = _
    rw [Env.base_eq (hr0 g), g17, BitVec.ofInt_natCast]
  have hd : AtDots E F G S tb c m t o st1.data :=
    { rsi := hrsi, rdx := hrdx, rcx := hrcx, r8 := hr8, keep := hK1, kept := hk1
      rdi := (hm.regs _ _ hregs.1).trans (hbase o)
      rsp := (hm.regs _ _ hregs.2).trans ((hbase 0).trans (BitVec.add_zero _)) }
  obtain ⟨hpre, hrd, hwr⟩ := dots_pre h ht (by omega) hd
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := below h hd.rsp
  have hroom := h.room
  have eo : (gJ E tb c m 17 + BitVec.ofNat 64 o).toNat = (gJ E tb c m 17).toNat + o := KeccakGkr.toNat_add_of_lt (by omega)
  have eo' : (argsAt E tb c m t o).out.toNat = (gJ E tb c m 17).toNat + o := eo
  have hspec : SpecR tr (Kraken.label! dotsSym) (fun d ↦ d = st1.data) (DotsPost (argsAt E tb c m t o) (fun i ↦ F (2048 * t + i)) fun i ↦ G (2048 * t + i)) := by
    rintro d rfl
    rw [dots_label hka]
    exact hdots ka hka tr _ _ _ _ hpre fun s P hs ↦ hl s P (hs.mono hrd hwr)
  have hgk : ∀ (d2 : MachineData) (j : Nat), j < 80 → gC σ [] (resW o) (A'.envAt k g st.data) d2 j = gOf σ (A'.envAt k g st.data) j := fun d2 j hj ↦
    gC_gok σ [] (resW o) _ d2 j (by
      simp only [exOf, resW, List.map_nil, List.nil_append, List.map_map, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, List.mem_range, Function.comp_apply, not_exists, not_and]
      omega)
  have hlow : ∀ (d2 : MachineData) (j : Nat), j < 50 → gC σ [] (resW o) (A'.envAt k g st.data) d2 j = g j := fun d2 j hj ↦ (hgk d2 j (by omega)).trans (gOf_low hσ hj)
  refine (At2.callR (B := C) (σ := σ) (res := []) (resM := resW o) (p := 8) (lim := dirtyF) (clim := outL o) (cp := []) (H' := noH)
    (P' := fun g' d ↦ Pc E F G S tb c m g' d ∧ Acc g' 80 (taskU F G E.n t) ∧ ∀ j, j < 80 → g' j = gOf σ (A'.envAt k g st.data) j)
    (Rc := scratch st1.data 920) hA hm hpc hspec rfl rfl hok fun st2 hq ↦ ?_).monoR fun _ h ↦ ⟨_, h⟩
  have hsame : SameOutside st1.data.dmem st2.data.dmem (scratch m S) := hq.same.mono fun q hq ↦ hq.elim (fun hq ↦ by
      have := (Sym.inRange_iff (by rw [eo']; omega)).1 hq
      rw [eo'] at this
      exact (hg.scr q).2 (by show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat; omega)) fun hq ↦ by
      rw [b5] at hq
      exact (hg.scr q).2 (by show (rspOf m).toNat - S ≤ _ ∧ _ < (rspOf m).toNat; omega)
  refine ⟨⟨fun q hn ↦ hq.same q fun hq ↦ hn ?_, fun q hs ↦ .inl (.inr ?_), fun r b n hr i hi hs ↦ ?_, hq.saved.2, hq.saved.1⟩, fun c hc ↦ (by cases hc),
    fresh2_none hCs, fun q hq ↦ (by rw [hCa] at hq; cases hq), fun q hq ↦ (by rw [hCb] at hq; cases hq), fun a ha ↦ ?_, ?_, ?_, hgk st2.data⟩
  · refine hq.elim (fun hq ↦ .inl ?_) fun hq ↦ .inr (.inl hq)
    have := (Sym.inRange_iff (by rw [eo']; omega)).1 hq
    rw [eo'] at this
    exact ⟨(0, o, o + 96), List.mem_singleton_self _, _, _, hr0 g, by rw [g17]; dsimp only; omega, by rw [g17]; dsimp only; omega⟩
  · rw [b5] at hs
    show (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat + 400 < (rspOf m).toNat
    omega
  · have hsr := b6 _ (LibcWitness.scratch_scratchRet hs)
    rcases hR.get hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hO⟩ | ⟨-, -, -, hO⟩
    · have e1 := (hg.frameB hA.fixed (i := i) hi).2
      rw [b5, e1, g17] at hs
      omega
    · exact (hg.read _ (hO.2.2 i hi)).2 hsr
    · exact (hg.own _ (hO.2.2 i hi)).2.1 hsr
  · exact ha.elim (fun ha ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcov ha)) fun ha ↦ ha.elim
  · refine ⟨⟨hq.df, fun q hn ↦ (hsame q fun hs ↦ hn (.inl hs)).trans (hK1.2 q hn)⟩, fun j hj ↦ (hlow st2.data j hj).trans (hP.low j hj)⟩
  · intro i hi
    have e1 : gC σ [] (resW o) (A'.envAt k g st.data) st2.data (80 + i) = NativeRustcX64.word st2.data.dmem (gJ E tb c m 17 + BitVec.ofNat 64 (o + 8 * i)) := by
      have hf : (resW o).find? (fun q ↦ q.2.2 == 80 + i) = some (0, o + 8 * i, 80 + i) := by interval_cases i <;> rfl
      unfold gC
      rw [List.find?_nil, hf]
      show NativeRustcX64.word _ ((A'.envAt k g st.data).base 0 + _) = _
      rw [Env.base_eq (hr0 g), g17]
    rw [e1]
    refine byteOf_inj fun u hu ↦ ?_
    have hb : ∀ u < 8, st2.data.dmem.get? (gJ E tb c m 17 + BitVec.ofNat 64 (o + 8 * i) + BitVec.ofNat 64 u) = some (Sym.byteOf (accW (taskU F G E.n t) i) u) := fun u hu ↦ by
      have := hq.sums (8 * i + u) (by omega)
      rw [sumsByte_eq _ (by omega), show (8 * i + u) / 8 = i by omega, show (8 * i + u) % 8 = u by omega] at this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o + 8 * i + u = o + (8 * i + u) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact this
    have := get?_of_word (d := st2.data.dmem) (fun u hu ↦ by rw [hb u hu]; rfl) hu
    rw [hb u hu] at this
    exact (Option.some.inj this).symm

end

end ProverX64V3Clmul.Whir.RoundMsg
