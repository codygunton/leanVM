module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Ready
public import ProverAsm.Bus.X64.Table.Jobs.Words
import ProverAsm.Bus.X64.Table.Prove.Bind.Going
import ProverAsm.Bus.X64.Table.Prove.Bind.FewVals
import ProverAsm.Bus.X64.Table.Prove.Bind.SumWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.SumWalks
import ProverAsm.Bus.X64.Table.Prove.Eval.Proof
import ProverAsm.Bus.X64.Table.Prove.Send.Proof
import ProverAsm.Bus.X64.Table.Jobs.Sums
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.X64.Reach
import ProverAsm.FieldE.Equiv
import ProverAsm.Heavy

/-!
# A turn of the loop that binds the challenge: the message from the accumulators (4489 to 4560)

- `Summed`: the workers' slots are added up and freed. The state is folded, its length still that before the fold, and the two accumulators are in registers and in the frame's words from 96, each coefficient the sum of
  two lanes.
- `reduce_sum`: the length is stored, and the accumulators' reductions are the message, to `Folded`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.FieldE (F192 F192Unreduced toE_add)
open ProverX64V3Clmul.KeccakGkr.RowsSums (den limbN limb half coef den_addT limb_add)
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- Four words, as an AVX register holds them: the lanes from `4` on are zero. -/
def four (y : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j < 4 then y j else 0#64

/-- **The accumulators' words** `y`: word `t` of coefficient `q` is number `4 q + t`, the slope's from `12` on. -/
structure SumWords (c : TCall) (y : Nat → BitVec 64) (U V : F192Unreduced) (m : MachineData) : Prop where
  mm7 : ∀ j < 8, lane64 (m.zmms.get512 .mm7) j = four y j
  mm2 : ∀ j < 8, lane64 (m.zmms.get512 .mm2) j = four (fun t ↦ y (4 + t)) j
  mem : ∀ t < 4, FW c m (96 + 8 * t) (y (8 + t)).toNat
  mm3 : ∀ j < 8, lane64 (m.zmms.get512 .mm3) j = four (fun t ↦ y (12 + t)) j
  mm4 : ∀ j < 8, lane64 (m.zmms.get512 .mm4) j = four (fun t ↦ y (16 + t)) j
  mm5 : ∀ j < 8, lane64 (m.zmms.get512 .mm5) j = four (fun t ↦ y (20 + t)) j
  lo : ∀ q < 3, ∀ h : Bool, y (4 * q + h.toNat) ^^^ y (4 * q + 2 + h.toNat) = half h (coef U q)
  hi : ∀ q < 3, ∀ h : Bool, y (12 + 4 * q + h.toNat) ^^^ y (12 + 4 * q + 2 + h.toNat) = half h (coef V q)

/-- **After the slots are freed** (4489). -/
structure Summed [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  held : Held c r i (rowsAt c.a r) { weighted c r i d rk with state := some (foldOf c r i d rk X).1 } σ' lines P d rk sp bytes pv m
  r15 : reg m .r15 = recOf P i
  r12 : reg m .r12 = off P.tables (tableBytes * 6)
  many : 4 ≤ varAt c.a r
  active : varAt c.a r < (tabOf c.a r i d).tau
  state : (tabOf c.a r i d).state = some X
  len : FW c m 160 (2 * (2 ^ varAt c.a r / 16) * (tabOf c.a r i d).form.width)
  sums : ∃ y U V, SumWords c y U V m ∧ U.reduce.toE + (tabOf c.a r i d).form.constant = (foldOf c r i d rk X).2.1 ∧ V.reduce.toE = (foldOf c r i d rk X).2.2

end

theorem vec_four [Kraken.Labels] {env : Env} {n : Nat} {z : BitVec 512} {y : Nat → BitVec 64} (h : ∀ j < 8, lane64 z j = four y j) (hy : ∀ t < 4, env.vars (n + t) = y t) :
    VecOk env [.var n, .var (n + 1), .var (n + 2), .var (n + 3)] z := fun j hj ↦ by
  have hj : j < 8 := by omega
  rw [h j hj]
  interval_cases j <;> first | exact (hy 0 (by decide)).symm | exact (hy 1 (by decide)).symm | exact (hy 2 (by decide)).symm | exact (hy 3 (by decide)).symm | rfl

theorem limb_reduce (U : F192Unreduced) {q : Nat} (hq : q < 3) : limb U.reduce q = ProverAsm.Field.Lanes.red (half false (coef U q)) (half true (coef U q)) := by
  have e : ∀ p : BitVec 128, ProverAsm.Field.reduce p = ProverAsm.Field.Lanes.red (half false p) (half true p) := ProverAsm.Field.reduce_eq
  rw [F192Unreduced.reduce_eq]
  interval_cases q <;> exact e _

theorem den_sumR {b : Nat → BitVec 64} {n q : Nat} {U : F192Unreduced} (hq : q < 3) (h : ∀ g : Bool, b (n + g.toNat) ^^^ b (n + 2 + g.toNat) = half g (coef U q)) : den b (sumR n) = limb U.reduce q := by
  rw [sumR, ProverAsm.Bus.X64.Table.Fold.den_redW rfl, den_two, den_two, h, h, limb_reduce U hq]

section
variable [Host] {c : TCall} {k r i : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {X : State}

/-- **The message from the accumulators.** -/
public theorem reduce_sum (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 4489 (Summed c r i X σ' lines P d rk sp bytes pv) (At k 4560 (Folded c r i X σ' lines P d rk sp bytes pv)) := by
  intro m h
  have H : HomeC c := he.home hS
  have h0 := h.held
  have hk := h0.keptC H
  have hi := h0.lt
  have hm4 := h.many
  obtain ⟨v, hb⟩ := h0.buffer he (X := (foldOf c r i d rk X).1) rfl
  let w := (tabOf c.a r i d).form.width
  let b := 2 ^ varAt c.a r / 16
  have e16 : 2 ^ varAt c.a r = 16 * b := by
    obtain ⟨t, ht⟩ : 2 ^ 4 ∣ 2 ^ varAt c.a r := Nat.pow_dvd_pow 2 hm4
    show _ = 16 * (2 ^ varAt c.a r / 16)
    rw [ht]
    omega
  have hb0 : 0 < b := by have := Nat.pow_pos (n := varAt c.a r) (a := 2) (by decide); omega
  have hV : stateVecs w (rowsAt c.a r) = 4 * b * w := by
    unfold stateVecs rowsAt
    rw [Nat.pow_succ, e16, show max 1 (16 * b * 2 / 8) = 4 * b by omega]
  have hV' : stateVecs w (rowsAt c.a (r + 1)) = 2 * b * w := by
    have : varAt c.a (r + 1) + 1 = varAt c.a r := by unfold varAt at hm4 ⊢; omega
    unfold stateVecs rowsAt
    rw [this, e16, show max 1 (16 * b / 8) = 2 * b by omega]
  have hle : 2 * b * w ≤ 4 * b * w := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, vec, hv⟩ := h0.vecs he H hb (X := (foldOf c r i d rk X).1) rfl
  change stateVecs w _ ≤ _ at a1
  change UsizeAt _ _ (stateVecs w _) at a5
  change ∀ u < stateVecs w _, _ at vec
  rw [hV] at a1 a5 vec
  obtain ⟨hT, -⟩ := h0.table he
  obtain ⟨s1, s2⟩ := h0.rec_seen H
  obtain ⟨n1, ⟨n2, n3⟩, n4⟩ := Eval.nib_word he H hk
  have hro : (addrOf ".LCPI336_5", 16) ∈ inputs c ++ consts := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨(".LCPI336_5", reduceNibbles), by simp [tableRodata, tableConsts], rfl⟩))))
  have hap : Apart (addrOf ".LCPI336_5") 16 (recOf P i) tableBytes := by
    refine ProverAsm.Runtime.Fragment.apart_of_disjoint (by decide) (by decide) n1.noWrap s1.noWrap fun q hq hq' ↦ ?_
    obtain ⟨b, hb, hx⟩ := (s2 q hq').2
    exact not_both_of_apart (he.ro_own H hk hro (Nat.succ_pos 15) hb) n1.noWrap (own_live hk hb).2.1 hq hx
  have as : ∀ a b : Nat, off (recOf P i) a + BitVec.ofNat 64 b = recOf P i + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  -- The constant of the form.
  have hwr := s1.noWrap
  unfold NoWrap at hwr
  simp only [tableBytes] at hwr
  have hK : EAt m.dmem (off (recOf P i) 128) (tabOf c.a r i d).form.constant := by
    have h1 : BytesAt m.dmem (off (off (recOf P i) 56) 72) (tabOf c.a r i d).form.constant.toBytes := hT.form.constant
    have e : off (off (recOf P i) 56) 72 = off (recOf P i) 128 := as 56 72
    rw [e] at h1
    have h2 : (off (recOf P i) 128).toNat = (recOf P i).toNat + 128 := toNat_add_ofNat _ _ (by omega)
    have h3 : Statement.Bus.EsAt m.dmem (off (recOf P i) 128) [(tabOf c.a r i d).form.constant] := ⟨by show _ + 24 * 1 ≤ _; omega, by simpa using h1⟩
    have := ProverAsm.Bus.X64.Table.Prove.Send.es_at h3 (j := 0) rfl
    rwa [show off (off (recOf P i) 128) (24 * 0) = off (recOf P i) 128 from BitVec.add_zero _] at this
  obtain ⟨k0, k1, k2⟩ := hK
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, as] at k1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, as] at k2
  obtain ⟨y, U, V, hY, hU, hVr⟩ := h.sums
  let K := F192.ofE (tabOf c.a r i d).form.constant
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), addrOf ".LCPI336_5", BitVec.ofNat 64 (2 * b * w), BitVec.ofNat 64 (4 * b * w), K.c0, K.c1, K.c2, y 8, y 9, y 10, y 11, y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, y 12, y 13,
    y 14, y 15, y 16, y 17, y 18, y 19, y 20, y 21, y 22, y 23]
  have hrs : sumT.regions (gh c vs) = frameReg c.m0 :: [(recOf P i, 224), (addrOf ".LCPI336_5", 16)] := rfl
  have cW : RegionsIn [(1, 224)] P i (P.blocks c.a.n ++ pv.block 1) (sumT.regions (gh c vs)) := fun p hp ↦ by
    rw [List.mem_singleton.mp hp]
    refine ⟨Nat.one_ne_zero, fun b n hb ↦ ?_⟩
    rw [hrs] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact ⟨Nat.le_refl _, s2⟩
  have h63 : 4 * b * w < 2 ^ 63 := by omega
  have cnd : ((SBool.and (.not (.cmp .ult .W64 (.var 22) (.var 23))) (.not (.cmp .eq .W64 (.var 22) (.var 23)))).eval (sumT.envAt k (gh c vs) m)) = false := by
    show ((!CmpOp.ult.apply .W64 (BitVec.ofNat 64 (2 * b * w)) (BitVec.ofNat 64 (4 * b * w))) && _) = false
    have hlt : 2 * b * w < 4 * b * w := Nat.mul_lt_mul_of_pos_right (by omega) (by show 0 < 1 + 2 * _; omega)
    rw [ult64, ofNat_word (by omega), ofNat_word (by omega), decide_eq_true hlt]
    rfl
  refine bind_walk (st := ⟨m, _⟩) [(1, 224)] H rfl hk h0.rounds.body.rbp hp wSum hrs ⟨s1, n1, trivial⟩ ⟨⟨.inr hap.symm, trivial⟩, trivial, trivial⟩ cW rfl rfl ⟨h.r15.trans (add_ofInt_zero _).symm, h.r12, trivial⟩
    ⟨frame_in H hrs (.ofNat h.len), .ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt a5), .of k0 rfl, .of k1 rfl, .of k2 rfl, frame_in H hrs (.of (hY.mem 0 (by decide)) rfl), frame_in H hrs (.of (hY.mem 1 (by decide)) rfl),
      frame_in H hrs (.of (hY.mem 2 (by decide)) rfl), frame_in H hrs (.of (hY.mem 3 (by decide)) rfl), n2, n3, trivial⟩ ⟨rfl, trivial⟩ trivial (fun p hp ↦ ?_) (fun p hp ↦ ?_) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(192, 256), (1152, 1200)], [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ _ _ _ ↦ absurd (cnd.symm.trans hl.2.1.1) (by decide)⟩,
      ⟨8, [(1152, 1200)], [(1, 168, 176)], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 t1 same ↦ .done _ (.inl ⟨hl.2.2, ?_⟩)⟩, trivial⟩
  · have hp : p ∈ [(RegMm.mm7, [Sym.var 31, .var 32, .var 33, .var 34]), (.mm2, [.var 35, .var 36, .var 37, .var 38]), (.mm3, [.var 39, .var 40, .var 41, .var 42]), (.mm4, [.var 43, .var 44, .var 45, .var 46]),
      (.mm5, [.var 47, .var 48, .var 49, .var 50])] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact vec_four (n := 31) hY.mm7 fun t ht ↦ by interval_cases t <;> rfl
    · exact vec_four (n := 35) hY.mm2 fun t ht ↦ by interval_cases t <;> rfl
    · exact vec_four (n := 39) hY.mm3 fun t ht ↦ by interval_cases t <;> rfl
    · exact vec_four (n := 43) hY.mm4 fun t ht ↦ by interval_cases t <;> rfl
    · exact vec_four (n := 47) hY.mm5 fun t ht ↦ by interval_cases t <;> rfl
  · rcases List.mem_append.mp hp with hp | hp
    · exact frame_bounds H hrs (bs := [(96, 32), (1152, 16)]) (by decide) p hp
    rw [List.mem_singleton.mp hp]
    exact align_ok (e := 4) rfl (by decide) n4
  -- At the store of the message.
  have hreg : (sumT.regions (gh c vs))[1]? = some (recOf P i, 224) := by rw [hrs]; rfl
  have rg := fun {q : Reg64} {x : Sym} (hx : wSum.S1.reg q = some x) ↦ hl.1.regs q x hx
  let nm : Nat → BitVec 64 := fun n ↦ if n < 24 then y n else limb K (n - 24)
  have tab : ∀ p ∈ sumE2, p.1.eval (sumT.envAt k (gh c vs) m) = den nm p.2 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
      have ht := List.mem_range.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [den_one] <;> interval_cases t <;> rfl
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hq := List.mem_range.mp hq
      rw [den_one]
      interval_cases q <;> rfl
  have nmy : ∀ n < 24, nm n = y n := fun n hn ↦ ite_eq_left hn
  have out : ∀ q < 3, ProverAsm.Runtime.WordAt st1.data.dmem (gf c.m0 (1152 + 8 * q)) 8 (limb (F192.ofE (foldOf c r i d rk X).2.1) q).toNat ∧
      ProverAsm.Runtime.WordAt st1.data.dmem (gf c.m0 (1176 + 8 * q)) 8 (limb (F192.ofE (foldOf c r i d rk X).2.2) q).toNat := fun q hq ↦ by
    have ht := List.all_eq_true.mp sum_terms q (List.mem_range.mpr hq)
    rw [Bool.and_eq_true] at ht
    have hr0 : (sumT.regions (gh c vs))[0]? = some (frameReg c.m0) := by rw [hrs]; rfl
    have l1 := leaf_terms hl.1 tab ht.1 hr0
    have l2 := leaf_terms hl.1 tab ht.2 hr0
    rw [show (frameReg c.m0).1 + BitVec.ofNat 64 (1152 + 8 * q + 8) = gf c.m0 (1152 + 8 * q) from H.slot _] at l1
    rw [show (frameReg c.m0).1 + BitVec.ofNat 64 (1176 + 8 * q + 8) = gf c.m0 (1176 + 8 * q) from H.slot _] at l2
    have g1 : ∀ g : Bool, g.toNat < 2 := fun g ↦ by cases g <;> decide
    rw [den_addT, den_sumR (U := U) hq fun g ↦ by have := g1 g; rw [nmy _ (by omega), nmy _ (by omega)]; exact hY.lo q hq g, den_one, show nm (24 + q) = limb K q by
      show (if 24 + q < 24 then _ else limb K (24 + q - 24)) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left], ← limb_add] at l1
    rw [den_sumR (U := V) hq fun g ↦ by have := g1 g; rw [nmy _ (by omega), nmy _ (by omega)]; exact hY.hi q hq g] at l2
    have e1 : U.reduce.add K = F192.ofE (foldOf c r i d rk X).2.1 := by
      rw [← hU]
      have : (U.reduce.add K).toE = U.reduce.toE + K.toE := toE_add _ _
      exact congrArg F192.ofE this
    have e2 : V.reduce = F192.ofE (foldOf c r i d rk X).2.2 := by rw [← hVr]; rfl
    rw [e1] at l1
    rw [e2] at l2
    exact ⟨l1, l2⟩
  have gz : ∀ o j : Nat, gf c.m0 o + BitVec.ofNat 64 j = gf c.m0 (o + j) := fun o j ↦ (gf_add c.m0 o j).symm
  refine ⟨?_, ⟨rg (x := .lit 10293942005418276) (by decide +kernel), (rg (x := .ptr 1 0) (by decide +kernel)).trans (add_ofInt_zero _), rg (x := .var 20) (by decide +kernel)⟩, by omega, h.active, h.state,
    ⟨(out 0 (by decide)).1, ?_, ?_⟩, ⟨(out 0 (by decide)).2, ?_, ?_⟩⟩
  · refine Held.folded (T := { weighted c r i d rk with state := some (foldOf c r i d rk X).1 }) (X := (foldOf c r i d rk X).1) he H h0 hb rfl t1 k1 (fun o n ho h168 j hj ↦ ?_) ?_ ?_ (fun u hu ↦ ?_)
    · simp only [tableBytes] at ho
      have e : (off (recOf P i) o + BitVec.ofNat 64 j).toNat = (recOf P i).toNat + (o + j) := by rw [as, toNat_add_ofNat _ _ (by omega)]
      have hin : InRange (recOf P i) 224 (off (recOf P i) o + BitVec.ofNat 64 j) := (inRange_iff hwr).mpr (by rw [e]; omega)
      refine same _ (s1.stack _ hin) fun p hp b n hb ↦ ?_
      rw [List.mem_singleton.mp hp] at hb ⊢
      rw [hreg] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [e]
      simp only
      omega
    · have h2 : ProverAsm.Runtime.WordAt st1.data.dmem (recOf P i + BitVec.ofNat 64 168) 8 (BitVec.ofNat 64 (2 * b * w)).toNat := leaf_word hl.1 (r := 1) (o := 168) (v := .var 22) (by decide +kernel) hreg
      rw [ofNat_word (by omega)] at h2
      show UsizeAt _ _ (stateVecs w _)
      rw [hV']
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt h2 (by omega)
    · show stateVecs w _ ≤ stateVecs w _
      rw [hV, hV']
      exact hle
    · change u < stateVecs w _ at hu
      rw [hV'] at hu
      obtain ⟨s5, e5, -, s6⟩ := hv u (by omega)
      refine x8_keep (vec u (by omega)) (Same.of_range fun q hq ↦ same q (s5.stack q hq) fun p hp b n hb hx ↦ ?_)
      rw [List.mem_singleton.mp hp] at hb hx
      rw [hreg] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at hx
      exact not_both_of_apart s6 hwr s5.noWrap ((inRange_iff hwr).mpr (by omega)) hq
  · exact (gz 1152 8).symm ▸ (out 1 (by decide)).1
  · exact (gz 1152 16).symm ▸ (out 2 (by decide)).1
  · exact (gz 1176 8).symm ▸ (out 1 (by decide)).2
  · exact (gz 1176 16).symm ▸ (out 2 (by decide)).2

end

#guard_axioms reduce_sum

end ProverAsm.Bus.X64.Table.Prove.Bind
