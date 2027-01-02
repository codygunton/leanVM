module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Lookup
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Index
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Base
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Setup
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Pay
public import ProverAsm.Model.KeccakGkr.Layer.Model
public meta import ProverAsm.Model.KeccakGkr.Layer.Model
import ProverAsm.Heavy

/-!
# `skip_sums`' end (x86-64)

`look_loop`: the mixed points' values (`2863` to `2911`). `bin_run`: the packs' own sums at the binary points (`2911` to
`2941`). `free3_run`: the tables, the totals and the group weights freed (`2941` to `2952`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Field.Powers ProverAsm.FieldE
open ProverX64V3Clmul.DispKit hiding wBytes
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip
open ProverX64V3Clmul.Trace (writesIn eval_load)

set_option Elab.async false

@[expose] public section

/-- The ternary index of binary point `q`. -/
def binP (q : Nat) : Nat := ProverAsm.Model.KeccakGkr.Layer.ternary q

abbrev tlCuts : List Nat := [2911, 2941, 2945, 2948, 2952]

def tlA : SState := initRo [0] [74480, 1944] [fr16, (.rbx, .ptr 1 0)]

/-- Byte `i` of the ternary points' buffer is of a binary point. -/
def inBin (i : Nat) : Bool := (List.range 16).any fun q ↦ decide (24 * binP q ≤ i ∧ i < 24 * binP q + 24)

def okTB (lf : Leaf) : Bool :=
  decide (lf.stop = .at 2941) && writesIn [1] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 16)) && keepR [.rbp, .r13] lf.S &&
    decide (lf.S.reg .rbx = some (.ptr 1 0)) &&
    (List.range 16).all (fun q ↦ (List.range 3).all fun t ↦
      wroteAt 1 (24 * binP q + 8 * t) 8 (.load 0 (4944 + 24 * q + 8 * t) 8) lf.S.mem) &&
    keepsBy 1 1944 ((List.range 16).map fun q ↦ (24 * binP q, 24 * binP q + 24)) lf.S.mem

/-- A free of the pointer in the frame's word `p`, unless the capacity in the word `o` is zero. -/
def okFr (o p r : Nat) (rs : List Reg64) (lf : Leaf) : Bool :=
  decide ((capC 0 o, true) ∈ lf.conds) && decide (lf.stop = .at r) && decide (lf.S.mem = []) &&
      decide (lf.S.reg .rsp = some (.ptr 0 16)) && keepR (.rbp :: rs) lf.S ||
    (decide ((capC 0 o, false) ∈ lf.conds) && decide (lf.stop = .call "free" r) && writesIn [0] lf.S &&
      decide (lf.S.reg .rsp = some (.ptr 0 8)) && keepR (.rbp :: rs) lf.S && decide (lf.S.reg .rdi = some (.load 0 p 8)) &&
      keepsBy 0 74480 [(0, 16)] lf.S.mem)

def okTD (lf : Leaf) : Bool :=
  decide (lf.stop = .call "free" 2948) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    keepR [.rbp, .rbx] lf.S && decide (lf.S.reg .rdi = some (.reg .r13)) && keepsBy 0 74480 [(0, 16)] lf.S.mem

end

public section

sym_walk ktlA := run code jumpTargets (tlCuts.erase 2911) 2911 tlA
sym_walk ktlC := run code jumpTargets (tlCuts.erase 2941) 2941 pyC
sym_walk ktlD := run code jumpTargets (tlCuts.erase 2945) 2945 pyC
sym_walk ktlE := run code jumpTargets (tlCuts.erase 2948) 2948 pyC

theorem okTB_run : ∃ lv, run code jumpTargets (tlCuts.erase 2911) 2911 tlA = some lv ∧ lv.all okTB = true :=
  ⟨_, ktlA, by heavy_decide⟩
theorem okTC_run : ∃ lv, run code jumpTargets (tlCuts.erase 2941) 2941 pyC = some lv ∧ lv.all (okFr 5328 80 2945 [.rbx, .r13]) = true :=
  ⟨_, ktlC, by heavy_decide⟩
theorem okTD_run : ∃ lv, run code jumpTargets (tlCuts.erase 2945) 2945 pyC = some lv ∧ lv.all okTD = true :=
  ⟨_, ktlD, by heavy_decide⟩
theorem okTE_run : ∃ lv, run code jumpTargets (tlCuts.erase 2948) 2948 pyC = some lv ∧ lv.all (okFr 2448 2456 2952 [.rbx]) = true :=
  ⟨_, ktlE, by heavy_decide⟩

theorem mixP_lt : ∀ i < 65, mixP i < 81 := by decide +kernel
theorem mixP_inj : ∀ i < 65, ∀ j < 65, mixP i = mixP j → i = j := by decide +kernel
theorem binP_lt : ∀ q < 16, binP q < 81 := by decide +kernel
theorem mix_bin : ∀ i < 65, ∀ q < 16, mixP i ≠ binP q := by decide +kernel
theorem point_cases : ∀ p < 81, (∃ i < 65, mixP i = p) ∨ ∃ q < 16, binP q = p := by decide +kernel

/-- An element where its bytes are kept. -/
theorem f192_keep {d d' : DataMem} {a : BitVec 64} {e : F192} (h : F192At d a e)
    (hk : ∀ j < 24, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) : F192At d' a e := by
  have hw : ∀ {o : Nat} {w : BitVec 64}, o + 8 ≤ 24 → KeccakF.WordAt d (a + BitVec.ofNat 64 o) w →
      KeccakF.WordAt d' (a + BitVec.ofNat 64 o) w := fun {o w} ho h i hi ↦ by
    have hi8 : i < 8 := by simpa using hi
    rw [← h i hi, add_add_ofNat]; exact hk _ (by omega)
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, hw (o := 8) (by decide) h1, hw (o := 16) (by decide) h2⟩
  have := hw (o := 0) (by decide) (by rw [BitVec.add_zero]; exact h0)
  rwa [BitVec.add_zero] at this

/-- A sum's tables, and totals, where their bytes are kept. -/
theorem TabAt.keep {d d' : DataMem} {B : BitVec 64} {s : F192} (h : TabAt d B s)
    (hk : ∀ q, InRange B 344064 q → d'.get? q = d.get? q) : TabAt d' B s := fun k hk' b hb ↦ by
  obtain ⟨e, he, hv⟩ := h k hk' b hb
  exact ⟨e, f192_keep he fun j hj ↦ hk _ (by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)), hv⟩

theorem QAt.keep {d d' : DataMem} {Q : BitVec 64} {v : ℕ → ℕ → BitVec 64} (h : QAt d Q v)
    (hk : ∀ q, InRange Q 3640 q → d'.get? q = d.get? q) : QAt d' Q v := fun n hn t ht ↦
  (h n hn t ht).of_agree fun i hi ↦ hk _ (by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega))

section
variable [Host] {k : Nat} {c : DispCtx} {X : BitVec 64 → Prop} {dr : List (Nat × Nat)} {m0 : MachineData} {σ : RtState}

/-- The value of a total: `PolyEval::eval` in the tables of `s`. -/
@[expose] def evV (s : F192) (w : ℕ → BitVec 64) : LeanVM.Parameters.E :=
  ProverAsm.Model.KeccakGkr.Clmul.PolyEval.eval (ProverAsm.Model.KeccakGkr.Clmul.PolyEval.new s.toE 56) 56 w

/-- **The evaluation loop** from point `i`, relative to its start `m0`. -/
theorem look_loop (hp : Placed code k) {B Q Z : BitVec 64} {s : F192} {v : ℕ → ℕ → BitVec 64}
    (hBX : ∀ q, InRange B 344064 q → X q) (hBN : NoWrap B 344064) (hB : TabAt m0.dmem B s)
    (hQX : ∀ q, InRange Q 3640 q → X q) (hQN : NoWrap Q 3640) (hQ : QAt m0.dmem Q v)
    (hZl : (Z, 1944) ∈ σ.live) (hZo : ∀ q, InRange Z 1944 q → ¬ X q ∧ ¬ skipK.Stk c q)
    (hw : ∀ i < 65, WordAt m0.dmem (c.base + BitVec.ofNat 64 (11488 + 8 * i)) 8 (mixP i))
    (h48 : WordAt m0.dmem (c.base + BitVec.ofNat 64 48) 8 (B + BitVec.ofNat 64 16).toNat) (f : Nat) :
    ∀ {i : Nat} {st : MachineState}, 65 = i + f + 1 → st.pc = Host.addrOf (k + 2863) → LSt c 16 X [(0, 16)] m0 σ st.data →
      (∀ j < i, ∃ e, F192At st.data.dmem (Z + BitVec.ofNat 64 (24 * mixP j)) e ∧ e.toE = evV s (v j)) →
      reg st.data .r9 = BitVec.ofNat 64 i → reg st.data .rdx = 56#64 → reg st.data .rsi = 344064#64 →
      reg st.data .r13 = Q → reg st.data .rbx = Z →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2911) ∧ LSt c 16 X [(0, 16)] m0 σ st'.data ∧
        (∀ j < 65, ∃ e, F192At st'.data.dmem (Z + BitVec.ofNat 64 (24 * mixP j)) e ∧ e.toE = evV s (v j)) ∧
        reg st'.data .r13 = Q ∧ reg st'.data .rbx = Z) st := by
  have hmono : ∀ {o a : Nat} {st : MachineState}, LSt c 16 X [(0, 16)] m0 σ st.data → 16 ≤ o → o + 8 ≤ 74480 →
      WordAt m0.dmem (c.base + BitVec.ofNat 64 o) 8 a → WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 a :=
    fun L h1 h2 h ↦ L.word h2 (fun i hi ab hab ↦ by rw [List.mem_singleton] at hab; subst hab; simp only; omega) h
  induction f with
  | zero | succ f ih =>
    intro i st hf hpc L hdone h9 hdx hsi h13 hbx
    have hi : i < 65 := by omega
    obtain ⟨-, hZN, -, -⟩ := L.live hZl
    have hZN' : Z.toNat + 1944 ≤ 2 ^ 64 := hZN
    refine Eventually.bind (look_turn hp hpc L hBX hBN (hB.keep fun q hq ↦ (L.keep q (hBX q hq)).1) hQX hQN
      (hQ.keep fun q hq ↦ (L.keep q (hQX q hq)).1) hZl hZo hi (mixP_lt i hi) (hmono L (by omega) (by omega) (hw i hi))
      (hmono L (by decide) (by decide) h48) h9 hdx hsi h13 hbx) fun st1 ⟨pc1, L1, he, hout, r9, rdx, rsi, r13, rbx⟩ ↦ ?_
    have hdone1 : ∀ j < i + 1, ∃ e, F192At st1.data.dmem (Z + BitVec.ofNat 64 (24 * mixP j)) e ∧ e.toE = evV s (v j) := fun j hj ↦ by
      by_cases hji : j = i
      · subst hji; exact he
      · obtain ⟨e, h1, h2⟩ := hdone j (by omega)
        refine ⟨e, f192_keep h1 fun a ha ↦ hout _ fun h ↦ ?_, h2⟩
        have hne : mixP j ≠ mixP i := fun h ↦ hji (mixP_inj j (by omega) i hi h)
        have h3 := mixP_lt j (by omega); have h4 := mixP_lt i hi
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), add_add_ofNat,
          toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h
        omega
    first
      | (rw [ite_eq_left (by omega)] at pc1
         exact .done _ ⟨pc1, L1, fun j hj ↦ hdone1 j (by omega), r13, rbx⟩)
      | (rw [ite_eq_right (by omega)] at pc1
         exact ih (i := i + 1) (by omega) pc1 L1 hdone1 r9 rdx rsi r13 rbx)

/-- **The binary points' sums copied** (`2911` to `2941`). -/
theorem bin_run (hp : Placed code k) {Z : BitVec 64} {bin : ℕ → F192} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 2911)) (L : LSt c 16 X dr m0 σ st.data)
    (hZl : (Z, 1944) ∈ σ.live) (hZo : ∀ q, InRange Z 1944 q → ¬ X q ∧ ¬ skipK.Stk c q)
    (hb : ∀ q < 16, F192At st.data.dmem (c.base + BitVec.ofNat 64 (4944 + 24 * q)) (bin q)) (hbx : reg st.data .rbx = Z) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2941) ∧ LSt c 16 X dr m0 σ st'.data ∧
      (∀ q < 16, F192At st'.data.dmem (Z + BitVec.ofNat 64 (24 * binP q)) (bin q)) ∧
      (∀ i < 65, ∀ e, F192At st.data.dmem (Z + BitVec.ofNat 64 (24 * mixP i)) e →
        F192At st'.data.dmem (Z + BitVec.ofNat 64 (24 * mixP i)) e) ∧
      reg st'.data .r13 = reg st.data .r13 ∧ reg st'.data .rbx = Z) st := by
  obtain ⟨hZM, hZN, -, -⟩ := L.live hZl
  have hf := L.fr
  let env : Env := { Env.ofMachine st.data [(c.base, 74480), (Z, 1944)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine wf_one 1 (W := (Z, 1944)) (fun e he ↦ ?_) (fun j hj h1 ↦ ?_) rfl fun j b n h1 hj ↦ ?_
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨fun j hj ↦ (L.frameAt hj).1, hf.frame_nw⟩
      · rw [List.mem_singleton] at he; subst he; exact ⟨hZM, hZN⟩
    · have : j < 2 := hj
      obtain rfl : j = 0 := by omega
      exact List.mem_singleton.mpr rfl
    · have : j < 2 := (List.getElem?_eq_some_iff.mp hj).1
      obtain rfl : j = 0 := by omega
      cases hj
      exact apart_of_off hf.frame_nw hZN (Nat.succ_pos _) (Nat.succ_pos _) fun q hq hin ↦ (hZo q hin).2 (hf.frame_stk hq)
  have hm : Match env tlA st.data := match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨L.rsp, hbx.trans (BitVec.add_zero _).symm, trivial⟩
    trivial trivial trivial
  obtain ⟨lv, hw, hall⟩ := okTB_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okTB, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1]; trivial
  obtain ⟨hm1, -, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okTB, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨hs1, hwi⟩, hsp⟩, hkr⟩, hrbx⟩, hws⟩, hko⟩ := hl
  rw [hs1] at hpc1
  have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  have hout : ∀ q, ¬ InRange Z 1944 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    ProverX64V3Clmul.Trace.get?_of_unwritten hm1 hwf hwi fun r hr b sz hb' h ↦ by
      rw [List.mem_singleton] at hr; subst hr
      cases (show some (Z, 1944) = some (b, sz) from hb'); exact hq h
  refine .done _ ⟨hpc1, L.writesD (D := InRange Z 1944) (fun _ h ↦ h) (hm1.regs .rsp _ hsp) (hm1.df.trans L.df) (kr .rbp (by simp)) (hm1.kept_ro hwf)
      (fun q hq ↦ hout q fun h ↦ hq (.inr h))
      (fun q hq ↦ ⟨(hZo q hq).1, (hZo q hq).2, (L.live_byte hZl hq).2.1, (L.live_byte hZl hq).2.2, (L.live_byte hZl hq).1⟩)
      fun j hj _ ↦ hout _ fun h ↦ (hZo _ h).2 (hf.frame_stack hj), fun q hq ↦ ?_, fun i hi e he ↦ ?_, kr .r13 (by simp),
      (hm1.regs .rbx _ hrbx).trans (BitVec.add_zero _)⟩
  · have hW : ∀ t < 3, KeccakF.WordAt st1.data.dmem (Z + BitVec.ofNat 64 (24 * binP q) + BitVec.ofNat 64 (8 * t))
        (env.load 0 (4944 + 24 * q + 8 * t) 8) := fun t ht ↦ by
      have := hm1.bytesAt_write (r := 1) (o := 24 * binP q + 8 * t) (n := 8) rfl
        (show 24 * binP q + 8 * t + 8 ≤ 1944 by have := binP_lt q hq; omega)
        (wroteAt_get (List.all_eq_true.mp (List.all_eq_true.mp hws q (List.mem_range.mpr hq)) t (List.mem_range.mpr ht)))
      rw [add_add_ofNat]; exact this
    obtain ⟨b0, b1, b2⟩ := hb q hq
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat] at b1
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat] at b2
    refine ⟨?_, ?_, ?_⟩
    · have := hW 0 (by decide)
      rw [show env.load 0 (4944 + 24 * q + 8 * 0) 8 = (bin q).c0 from KeccakF.load_of_wordAt b0, add_add_ofNat] at this; exact this
    · have := hW 1 (by decide)
      rwa [show env.load 0 (4944 + 24 * q + 8 * 1) 8 = (bin q).c1 from KeccakF.load_of_wordAt b1] at this
    · have := hW 2 (by decide)
      rwa [show env.load 0 (4944 + 24 * q + 8 * 2) 8 = (bin q).c2 from KeccakF.load_of_wordAt b2] at this
  · refine f192_keep he fun j hj ↦ ?_
    have h1 := mixP_lt i hi
    have := hm1.mem 1 Z 1944 rfl (24 * mixP i + j) (by omega)
    unfold memByte at this
    rw [keepsBy_none hko (by omega) fun ab hab ↦ ?_] at this
    · rw [add_add_ofNat]; exact this
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hab
      have := mix_bin i hi q (List.mem_range.mp hq)
      simp only; omega

/-- **One of the last frees**: the block `b` of `Ls` at the frame's word `p`, its capacity's word `o` not zero. -/
theorem fr_one (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hfree : FreeSpec c.rt Si) {cuts : List Nat} {i r o p : Nat}
    {rs : List Reg64} (hrun : ∃ lv, run code jumpTargets cuts i pyC = some lv ∧ lv.all (okFr o p r rs) = true)
    (hrs : ∀ r ∈ rs, calleeSaved r = true) {Ls Ls' : List (BitVec 64 × Nat)} {st : MachineState} {b : BitVec 64 × Nat} {cap : Nat}
    (hpc : st.pc = Host.addrOf (k + i)) (H : Hp c 16 X Ls dr m0 σ st.data) (hb : b ∈ Ls) (hsub : ∀ x ∈ Ls', x ∈ Ls ∧ x ≠ b)
    (hcap : WordAt st.data.dmem (c.base + BitVec.ofNat 64 o) 8 cap) (hc0 : 0 < cap) (hc64 : cap < 2 ^ 64)
    (hptr : WordAt st.data.dmem (c.base + BitVec.ofNat 64 p) 8 b.1.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + r) ∧ ∃ σ',
      Adv c X Ls Ls' [(0, 16)] σ st.data σ' st'.data ∧ ∀ r ∈ rs, reg st'.data r = reg st.data r) st := by
  have hfG : "free" ∈ runtimeSyms := by decide
  have hwf := H.ls.wfG (rs := []) (ro := []) hfG (ret := (Host.addrOf (k + r)).toBitVec) (by simp) (by simp)
  have hm : Match (LEnv st.data c ([] ++ [(gotAddr "free", 8)]) [1] (Host.addrOf (k + r)).toBitVec) pyC st.data :=
    gS_match (rs := []) (ss := []) (ro := []) (known := [fr16]) (lb := []) (al := []) trivial rfl ⟨H.ls.rsp, trivial⟩ trivial
      trivial (H.ls.regGot hfG).2
  obtain ⟨lv, hw, hall⟩ := hrun
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okFr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · rw [h.1.1.1.2]; trivial
    · rw [h.1.1.1.1.1.2]; rfl
  obtain ⟨hm1, hcs, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okFr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨hc, -⟩, -⟩, -⟩, -⟩ | ⟨⟨⟨⟨⟨⟨-, hs1⟩, hwi⟩, hsp⟩, hkr⟩, hdi⟩, hko⟩
  · have h1 : CmpOp.apply .eq .W64 (Env.load _ 0 o 8) (BitVec.ofNat 64 0) = true := mem_of_allOf hcs hc
    rw [eval_load (r := 0) hcap] at h1
    have h2 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 cap) (BitVec.ofNat 64 0) = true := h1
    rw [ProverX64V3Clmul.Trace.eq_apply hc64 (by decide), decide_eq_true_eq] at h2
    omega
  rw [hs1] at hpc1
  have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  exact H.walkFree hSi hfree (H.step hm1 hwf rfl rfl rfl hwi hko (dr' := [(0, 16)]) (by simp) (fun _ h ↦ h) (r' := 8) hsp (keepR_rbp hkr))
    hpc1.1 hpc1.2 ((hm1.regs .rdi _ hdi).trans (eval_load64 (r := 0) hptr)) hb hsub
    fun st2 σ2 hpc2 hr2 hA _ ↦ .done _ ⟨hpc2, σ2, hA, fun r hr ↦ (hr2 r (hrs r hr)).trans (kr r (List.mem_cons_of_mem _ hr))⟩

/-- **The totals freed** (`2945` to `2948`). -/
theorem fr_tot (hp : Placed code k) {Si : Nat} (hSi : Si + 8 ≤ c.S) (hfree : FreeSpec c.rt Si)
    {Ls Ls' : List (BitVec 64 × Nat)} {st : MachineState} {b : BitVec 64 × Nat}
    (hpc : st.pc = Host.addrOf (k + 2945)) (H : Hp c 16 X Ls dr m0 σ st.data) (hb : b ∈ Ls) (hsub : ∀ x ∈ Ls', x ∈ Ls ∧ x ≠ b)
    (h13 : reg st.data .r13 = b.1) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2948) ∧ ∃ σ',
      Adv c X Ls Ls' [(0, 16)] σ st.data σ' st'.data ∧ reg st'.data .rbx = reg st.data .rbx) st := by
  have hfG : "free" ∈ runtimeSyms := by decide
  have hwf := H.ls.wfG (rs := []) (ro := []) hfG (ret := (Host.addrOf (k + 2948)).toBitVec) (by simp) (by simp)
  have hm : Match (LEnv st.data c ([] ++ [(gotAddr "free", 8)]) [1] (Host.addrOf (k + 2948)).toBitVec) pyC st.data :=
    gS_match (rs := []) (ss := []) (ro := []) (known := [fr16]) (lb := []) (al := []) trivial rfl ⟨H.ls.rsp, trivial⟩ trivial
      trivial (H.ls.regGot hfG).2
  obtain ⟨lv, hw, hall⟩ := okTD_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okTD, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1]; rfl
  obtain ⟨hm1, -, hpc1⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okTD, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨hs1, hwi⟩, hsp⟩, hkr⟩, hdi⟩, hko⟩ := hl
  rw [hs1] at hpc1
  have kr := keepR_get hkr hm1 (m := st.data) fun _ ↦ rfl
  exact H.walkFree hSi hfree (H.step hm1 hwf rfl rfl rfl hwi hko (dr' := [(0, 16)]) (by simp) (fun _ h ↦ h) (r' := 8) hsp (keepR_rbp hkr))
    hpc1.1 hpc1.2 ((hm1.regs .rdi _ hdi).trans h13) hb hsub
    fun st2 σ2 hpc2 hr2 hA _ ↦ .done _ ⟨hpc2, σ2, hA, (hr2 .rbx (by decide)).trans (kr .rbx (by simp))⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
