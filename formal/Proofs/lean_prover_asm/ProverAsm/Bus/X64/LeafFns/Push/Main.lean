module

public import ProverAsm.Bus.X64.LeafFns.Push.Sum
public import ProverAsm.Bus.X64.LeafFns.Post
import all ProverAsm.Bus.X64.LeafFns.Push.Cuts
import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Heavy

/-!
# `leaf::push_terms` meets its contract

- `const_arm`, `arms`: each arm to the function's end;
- `step`: a call, by the contract of the calls on lower coordinates; `rec_all`: each height;
- `push_to`: the contract `PushTermsPost`, the hole left alone, or a stop of `add_term`.
-/

namespace ProverAsm.Bus.X64.LeafFns.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LeafFns.Mul
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff SpecTo blks inRegions_nil vblk)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq load_usize)
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord addTerm pushTerms)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt)
open ProverAsm.Bus.X64.LeafFns.Add (AddTo)
open ProverX64V3Clmul.Bus.LeafPushTerms

set_option linter.unusedSectionVars false

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc Sf k : Nat} {σ : RtState} {m : MachineData} {gv r0 : List Blk}
  {c : Coord} {w : E} {pub : Nat} {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **`Const`'s arm.** -/
theorem const_arm {v : K} (F : Fx (pm rt Sf σ m gv r0) inputs) (hw : BytesAt m.dmem (reg m .rsi) w.toBytes) (hp : Placed code k)
    (hc : TCoordAt st.data.dmem (reg m .rdi) (.const v)) (hA : AtO (pm rt Sf σ m gv r0) k 7 [1, 2] (arm 0) blG (HdP (ts, kc)) g st) :
    Eventually (step1 Host.exe) (Done Stp rt Sf σ m gv (ts, kc + w * ofK v)) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := J) w0 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hck := ckK
  simp only [eg, Bool.and_eq_true] at hck
  have b4 : ((arm 0).envAt k g st.data).base 4 = reg m .rdi := Env.base_eq (regs_at hA).2.2.2
  have b3 : ((arm 0).envAt k g st.data).base 3 = reg m .rsi := Env.base_eq (regs_at hA).2.2.1
  have hx := load_K (env := (arm 0).envAt k g st.data) b4 hc.2
  have hB := AtO.edge (B := done 0) (σs := σK) (bl' := blG) (P' := HdP (ts, kc + w * ofK v)) F.ok hA hm hpc hck.1 hck.2 fun σ' H ↦ by
    show HeldO _ (blG g) [] _ σ' _
    refine H.move .rfl opIn_nil fun d hd ↦ ?_
    have hH : HdP (ts, kc) g d := H.box d hd
    obtain ⟨-, σ1, H1⟩ := hA.p
    have hl := w_loads F hw H1 (env := (arm 0).envAt k g st.data) rfl b3
    have hk := eval_mulLk (ws := fun l ↦ .load 3 (8 * l) 8) (ks := fun l ↦ .var (53 + l)) (env := (arm 0).envAt k g st.data) hl hx hH.k
    exact ⟨hH.len, hH.le, hH.lt, hH.ne, hH.al, fun l hl ↦ by
      interval_cases l
      · exact hk 0 (by decide)
      · exact hk 1 (by decide)
      · exact hk 2 (by decide), hH.arr⟩
  exact fin hp F.ok (by decide) hB

omit [Host] in
theorem at0 {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d (off a 0) v) : UsizeAt d a v := by
  rwa [show off a 0 = a from BitVec.add_zero a] at h

/-- **Each arm** to the function's end. -/
theorem arms (h : PushTermsPre rt S σ c w pub ts kc tp cap inputs m) (F : Fx (pm rt Sf σ m gv r0) inputs) (hadd : AddTo Stp rt Sc) (hSc : Sc + 112 ≤ Sf)
    (hrec : Rec Stp rt S c.height) (hSf : S + 112 * c.height ≤ Sf) (hfit : PushTermsFit c ts) (hp : Placed code k)
    (hA : AtO (pm rt Sf σ m gv r0) k 7 [1, 2] (arm (tagC c)) blG (HdP (ts, kc)) g st) :
    Eventually (step1 Host.exe) (Done Stp rt Sf σ m gv (pushTerms pub w c (ts, kc))) st := by
  have hw := h.2.2.2.2.2.1
  have hpub := h.2.2.2.2.2.2.1
  have hpl := h.2.2.2.2.2.2.2.1
  have hz : ∀ {t : Nat}, AtO (pm rt Sf σ m gv r0) k 7 [1, 2] (arm t) blG (HdP (ts, kc)) g st →
      TCoordAt st.data.dmem (reg m .rdi) c ∧ ((arm t).envAt k g st.data).base 4 = reg m .rdi ∧
      ∀ l < 3, (Sym.load 3 (8 * l) 8).eval ((arm t).envAt k g st.data) = BitVec.ofNat 64 (limbW w l) := fun hA ↦ by
    obtain ⟨-, σ1, H⟩ := hA.p
    exact ⟨coord_now F h.2.2.2.2.1 H, Env.base_eq (regs_at hA).2.2.2, w_loads F hw H rfl (Env.base_eq (regs_at hA).2.2.1)⟩
  have fit1 : (c.pieces 0).length = 1 → ts.size < 2 ^ 51 := fun e ↦ by
    have : ts.size + (c.pieces 0).length ≤ 2 ^ 51 := hfit
    omega
  cases c with
  | const v => exact const_arm F hw hp (hz hA).1 hA
  | col i =>
    change AtO _ k 7 [1, 2] (arm 1) blG _ g st at hA
    obtain ⟨hc, b4, hl⟩ := hz hA
    have l8 := load_usize (env := (arm 1).envAt k g st.data) (r := 4) (off := 8) (by rw [b4]; exact hc.2)
    exact At2.walk hp hA (cuts := cuts) (jt := J) w1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
      call_arm (s := .col i) F.ok hadd hSc hp (by decide) hA hm hpc ck1 hl (fun fr ↦
        ⟨at0 (fr 0 0 (.lit 0) (.head _) (by decide) rfl (by decide)), fr 8 i (.load 4 8 8) (.tail _ (.head _)) (by decide) l8 hc.2.1⟩) (fit1 rfl), trivial⟩
  | scaled i x =>
    change AtO _ k 7 [1, 2] (arm 2) blG _ g st at hA
    obtain ⟨hc, b4, hl⟩ := hz hA
    have l8 := load_usize (env := (arm 2).envAt k g st.data) (r := 4) (off := 8) (by rw [b4]; exact hc.2.1)
    have hx := eval_mulL (ws := fun l ↦ .load 3 (8 * l) 8) hl (load_K (env := (arm 2).envAt k g st.data) b4 hc.2.2)
    exact At2.walk hp hA (cuts := cuts) (jt := J) w2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
      call_arm (s := .col i) F.ok hadd hSc hp (by decide) hA hm hpc ck2 hx (fun fr ↦
        ⟨at0 (fr 0 0 (.lit 0) (.head _) (by decide) rfl (by decide)), fr 8 i (.load 4 8 8) (.tail _ (.head _)) (by decide) l8 hc.2.1.1⟩) (fit1 rfl), trivial⟩
  | prod i j x =>
    change AtO _ k 7 [1, 2] (arm 3) blG _ g st at hA
    obtain ⟨hc, b4, hl⟩ := hz hA
    have l8 := load_usize (env := (arm 3).envAt k g st.data) (r := 4) (off := 8) (by rw [b4]; exact hc.2.1)
    have l16 := load_usize (env := (arm 3).envAt k g st.data) (r := 4) (off := 16) (by rw [b4]; exact hc.2.2.1)
    have hx := eval_mulL (ws := fun l ↦ .load 3 (8 * l) 8) hl (load_K (env := (arm 3).envAt k g st.data) b4 hc.2.2.2)
    exact At2.walk hp hA (cuts := cuts) (jt := J) w3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
      call_arm (s := .prod i j) F.ok hadd hSc hp (by decide) hA hm hpc ck3 hx (fun fr ↦
        ⟨at0 (fr 0 1 (.lit 1) (.head _) (by decide) rfl (by decide)), fr 8 i (.load 4 8 8) (.tail _ (.head _)) (by decide) l8 hc.2.1.1,
          fr 16 j (.load 4 16 8) (.tail _ (.tail _ (.head _))) (by decide) l16 hc.2.2.1.1⟩) (fit1 rfl), trivial⟩
  | index =>
    change AtO _ k 7 [1, 2] (arm 4) blG _ g st at hA
    obtain ⟨hc, b4, hl⟩ := hz hA
    exact At2.walk hp hA (cuts := cuts) (jt := J) w4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
      call_arm (s := .index) F.ok hadd hSc hp (by decide) hA hm hpc ck4 hl (fun fr ↦ at0 (fr 0 2 (.lit 2) (.head _) (by decide) rfl (by decide))) (fit1 rfl), trivial⟩
  | publicCol s =>
    change AtO _ k 7 [1, 2] (arm 5) blG _ g st at hA
    obtain ⟨hc, b4, hl⟩ := hz hA
    have l8 := load_usize (env := (arm 5).envAt k g st.data) (r := 4) (off := 8) (by rw [b4]; exact hc.2)
    have hs : pub + s < 2 ^ 64 := hpl s (List.mem_singleton_self _)
    have e3 : g 3 = BitVec.ofNat 64 pub := by
      rw [← hpub, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hA.fixed.regs .rdx
    have hv : (Sym.bin .add .W64 (.load 4 8 8) (.var 3)).eval ((arm 5).envAt k g st.data) = BitVec.ofNat 64 (pub + s) := by
      show BinOp.apply .add .W64 (((arm 5).envAt k g st.data).load 4 8 8) (g 3) = _
      rw [add_eq, l8, e3, ← BitVec.ofNat_add, Nat.add_comm]
    exact At2.walk hp hA (cuts := cuts) (jt := J) w5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
      call_arm (s := .col (pub + s)) F.ok hadd hSc hp (by decide) hA hm hpc ck5 hl (fun fr ↦
        ⟨at0 (fr 0 0 (.lit 0) (.head _) (by decide) rfl (by decide)), fr 8 (pub + s) _ (.tail _ (.head _)) (by decide) hv hs⟩) (fit1 rfl), trivial⟩
  | sum cs => exact sum_arm h F hrec hSf hfit hp hA

/-- **A call**, by the contract of the calls on lower coordinates. -/
theorem step (hp : Placed code k) (hadd : AddTo Stp rt Sc) (hSc : Sc + 112 ≤ S) (hrec : Rec Stp rt S c.height) (hfit : PushTermsFit c ts)
    (h : PushTermsPre rt S σ c w pub ts kc tp cap inputs m) : ∃ r0, (pm rt (S + 112 * c.height) σ m (vblk tp 48 cap) r0).Ok ∧
      Eventually (step1 Host.exe) (Done Stp rt (S + 112 * c.height) σ m (vblk tp 48 cap) (pushTerms pub w c (ts, kc))) ⟨m, Kraken.label! pushTermsLabel⟩ := by
  obtain ⟨r0, F⟩ := fx h (by omega)
  refine ⟨r0, F.ok, ?_⟩
  rw [show Kraken.label! pushTermsLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hA := start (k := k) h F
  have h' := h
  obtain ⟨-, -, -, -, -, -, -, -, ht, hc, -, hk, -, hjt, -⟩ := h'
  exact Eventually.bind (jump hp F.ok (tag_lt c) ht hc hk hjt hA) fun st1 ⟨g, hB⟩ ↦ arms h F hadd (by omega) hrec (Nat.le_refl _) hfit hp hB

/-- **The calls of each height.** -/
theorem rec_all (hp : Placed code k) (hadd : AddTo Stp rt Sc) (hSc : Sc + 112 ≤ S) : ∀ n, Rec Stp rt S n
  | 0 => fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | n + 1 => fun c hc w pub ts kc tp cap inputs hfit σ m h ↦ by
    obtain ⟨r0, -, hE⟩ := step hp hadd hSc (fun c' hc' ↦ rec_all hp hadd hSc n c' (by omega)) hfit h
    exact hE.mono fun st hs ↦ hs.imp_left fun ⟨h1, h2, σ2, came, h3, h4⟩ ↦ ⟨h1, h2, σ2, came, h3, h4⟩

/-- **`push_terms` meets its contract**, its stops in `Stp`. -/
theorem push_to (hp : Placed code k) (hadd : AddTo Stp rt Sc) (hSc : Sc + 112 ≤ S) :
    SpecTo Stp (Kraken.label! pushTermsLabel) (fun m ↦ PushTermsPre rt S σ c w pub ts kc tp cap inputs m ∧ PushTermsFit c ts)
      fun m m' ↦ PushTermsPost rt S σ c w pub ts kc tp cap m m' ∧ HoleKept m m' := fun m ⟨h, hfit⟩ ↦ by
  obtain ⟨r0, C, hE⟩ := step hp hadd hSc (rec_all hp hadd hSc _) hfit h
  refine hE.mono fun st hs ↦ hs.imp_left fun ⟨h1, h2, σ2, came, E, tp', cap', hcm, ht, hc, hk⟩ ↦ ⟨h1, h2, ?_, E.hole⟩
  subst hcm
  refine ⟨σ2, tp', cap', Eff.relPost E fun p hp ↦ ?_, E.df, Eff.perm E, Eff.blocksLive E, Eff.moved C E,
    Eff.notOwned (z := pm rt (S + 112 * c.height) σ m (vblk tp 48 cap) r0) E fun p hp ↦ (C.wl p hp).2.1, ht, hc, hk⟩
  rcases hp with ⟨b, hb, ha⟩ | hp
  · simp only [wlP, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .inl ha
    · exact .inr (.inl ha)
  · exact .inr (.inr hp)

end

#guard_axioms push_to

end ProverAsm.Bus.X64.LeafFns.Push
