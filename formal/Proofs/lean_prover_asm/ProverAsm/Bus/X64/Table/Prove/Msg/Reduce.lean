module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Drop
import all ProverAsm.Bus.X64.Table.Prove.Msg.UpWalks
import ProverAsm.Bus.X64.Table.Prove.Bind.FewVals
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Free
import ProverAsm.Bus.X64.Table.Prove.Bind.Terms
import ProverAsm.Bus.X64.Table.Prove.Eval.Proof
import ProverAsm.Bus.X64.Table.Prove.Msg.Join
import ProverAsm.Bus.X64.Table.Jobs.Sums
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
import ProverAsm.FieldE.Equiv
import ProverAsm.Heavy

/-!
# A table's first active round: the message from the sums (2691 to 2784)

- `red_terms`: the walk leaves the three reductions, the constant added to the first two. `reduce_large`: to the place where the large path meets the small one.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.FieldE (F192 F192Unreduced toE_add)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Bus.X64.Table.Prove.Bind (nms sumR nfB nfB_sound leaf_terms hasTerms den_one den_two)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

section

/-- A word with these terms. -/
theorem sym_terms [Kraken.Labels] {env : Env} {e : List (Sym × List Term)} {b : Nat → BitVec 64} {s : Option Sym} {t : List Term} (he : ∀ p ∈ e, p.1.eval env = den b p.2) (h : symTerms e s t = true) : ∃ x, s = some x ∧ x.eval env = den b t := by
  unfold symTerms at h
  split at h
  · rename_i l hl
    obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.mp hl
    exact ⟨x, hx, (nfB_sound he hl).trans (eq_of_addT (of_decide_eq_true h))⟩
  · cases h

theorem den_red {b : Nat → BitVec 64} {n q : Nat} {U : F192Unreduced} (hq : q < 3) (h : ∀ g : Bool, b (n + g.toNat) ^^^ b (n + 2 + g.toNat) = half g (coef U q)) : den b (sumR n) = limb U.reduce q := by
  rw [sumR, ProverAsm.Bus.X64.Table.Fold.den_redW rfl, den_two, den_two, h, h, ProverAsm.Bus.X64.Table.Fold.limb_reduce U hq]

variable [Host] {c : TCall} {k r i : Nat} {v q : BitVec 64} {F : Nat → BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}

/-- **The message from the sums** (2691): to the free of the linear part (2017), or, where there is none, to the place behind it (2024). -/
public theorem reduce_large (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 2691 (Dropped c r i v q F σ' lines P d sp bytes pv) fun st ↦
    At k 2017 (Lined c r i v q σ' lines P d sp bytes pv) st ∨ At k 2024 (Meet c r i v σ' lines P d sp bytes pv) st := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.tail.keptC H
  obtain ⟨n1, ⟨n2, n3⟩, n4⟩ := Eval.nib_word he H hk
  have hlen : (tab d i).form.lin.length < 2 ^ 64 := by rw [← h.tail.lin.vec.1.2]; exact wordOf_lt_pow _ _ 8
  let K := F192.ofE (tab d i).form.constant
  let vs : List (BitVec 64) := [addrOf ".LCPI336_5", BitVec.ofNat 64 (tab d i).form.lin.length, K.c0, K.c1, K.c2] ++ (List.range 36).map F
  have hrs : redT.regions (gh c vs) = frameReg c.m0 :: [(addrOf ".LCPI336_5", 16)] := rfl
  have far : ∀ n < 36, gh c vs (24 + n) = F n := fun n hn ↦ Bind.gh_far (hd := [_, _, _, _, _]) hn
  obtain ⟨U, u1, u2, u3, u4⟩ := h.value
  let nm : Nat → BitVec 64 := fun n ↦ if n < 36 then F n else limb K (n - 36)
  have tab : ∀ p ∈ redE, p.1.eval (redT.envAt k (gh c vs) m) = den nm p.2 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj := List.mem_range.mp hj
      rw [den_one]
      exact (far j hj).trans (ite_eq_left hj).symm
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj := List.mem_range.mp hj
      rw [den_one]
      interval_cases j <;> rfl
  have red : ∀ p < 3, ∀ q < 3, den nm (sumR (12 * p + 4 * q)) = limb (U p).reduce q := fun p hp q hq ↦ den_red hq fun g ↦ by
    have hg : g.toNat < 2 := by cases g <;> decide
    rw [show nm (12 * p + 4 * q + g.toNat) = F _ from ite_eq_left (by omega), show nm (12 * p + 4 * q + 2 + g.toNat) = F _ from ite_eq_left (by omega)]
    exact u1 p hp q hq g
  have withK : ∀ {V : F192Unreduced} {x : E} {t : List Term} {q : Nat}, V.reduce.toE + (Msg.tab d i).form.constant = x → q < 3 → den nm t = limb V.reduce q → den nm (addT t (nms [36 + q])) = limb (F192.ofE x) q := fun {V x t q} hx hq ht ↦ by
    rw [den_addT, ht, den_one, show nm (36 + q) = limb K q by
      show (if 36 + q < 36 then _ else limb K (36 + q - 36)) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left], ← limb_add]
    have : V.reduce.add K = F192.ofE x := by
      rw [← hx]
      have : (V.reduce.add K).toE = V.reduce.toE + K.toE := toE_add _ _
      exact congrArg F192.ofE this
    rw [this]
  have o0 : ∀ q < 3, den nm (redO 0 q) = limb (F192.ofE (got c r i d).2.1) q := fun q hq ↦ withK u2 hq (red 0 (by decide) q hq)
  have o1 : ∀ q < 3, den nm (redO 1 q) = limb (F192.ofE (got c r i d).2.2.1) q := fun q hq ↦ withK u3 hq (red 1 (by decide) q hq)
  have o2 : ∀ q < 3, den nm (redO 2 q) = limb (F192.ofE (got c r i d).2.2.2) q := fun q hq ↦ by
    have e : (U 2).reduce = F192.ofE (got c r i d).2.2.2 := by rw [← u4]; rfl
    rw [← e]
    exact red 2 (by decide) q hq
  have hzero : ∀ b : Bool, (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (Msg.tab d i).form.lin.length) (BitVec.ofNat 64 0)) = b → b = decide (¬ (Msg.tab d i).form.lin.length = 0) := fun b hb ↦ by
    rw [← hb, eq64, decide_not]
    congr 1
    rw [decide_eq_decide]
    exact ⟨fun e ↦ by have := congrArg BitVec.toNat e; rwa [ofNat_word hlen] at this, fun e ↦ by rw [e]⟩
  let L : List (Nat × Nat) := [(352, 368), (320, 336), (32, 48)]
  -- What both leaves have.
  have key : ∀ (lf : Leaf) (st1 : MachineState), lf.Holds (redT.envAt k (gh c vs) m) k st1 → lf.S = wRed.S0 → KeptC c (depth c.m0) σ' lines (ownT c r i v q [] P d pv) st1.data → Stay c L (ownT c r i v q [] P d pv) m st1.data →
      Made2 c r i v (someBlock q (256 * (Msg.tab d i).form.lin.length)) σ' lines P d sp bytes pv st1.data ∧ FW c st1.data 960 q.toNat := by
    intro lf st1 hl hS k1 s1
    have hm := hl.1
    rw [hS] at hm
    have ok := red_ok
    unfold redOk at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨a0, a1⟩, a2⟩, ⟨b0, b1⟩, b2⟩, ⟨c0, c1⟩, c2⟩ := ok
    have fr : ∀ {o : Nat} {t : List Term} {x : BitVec 64}, hasTerms redT wRed.S0 redE 0 (o + 8) t = true → den nm t = x → FW c st1.data o x.toNat := fun {o t x} h1 h2 ↦ by
      have := leaf_terms hm tab h1 (show (redT.regions (gh c vs))[0]? = some (frameReg c.m0) by rw [hrs]; rfl)
      rw [show (frameReg c.m0).1 + BitVec.ofNat 64 (o + 8) = gf c.m0 o from H.slot _, h2] at this
      exact this
    obtain ⟨x0, e0, v0⟩ := sym_terms tab c0
    obtain ⟨x1, e1, v1⟩ := sym_terms tab c1
    obtain ⟨x2, e2, v2⟩ := sym_terms tab c2
    obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp e0
    obtain ⟨ls', hls', rfl⟩ := Option.map_eq_some_iff.mp e1
    obtain rfl := Option.some.inj (hls.symm.trans hls')
    have g8 : ∀ o, tf c.m0 o + 8#64 = tf c.m0 (o + 8) := fun o ↦ (gf_add c.m0 o 8).symm
    have T := h.tail.stay he H s1 k1 (fun _ h ↦ h) (hm.regs .r14 (.reg .r14) (by decide +kernel)) (hm.regs .r12 (.reg .r12) (by decide +kernel)) (by decide)
    refine ⟨⟨by have := T.act; rwa [List.append_nil] at this, T.lin.record, T.vec, T.align, T.state, ⟨⟨fr (o := 352) a0 (o0 0 (by decide)), by rw [g8]; exact fr (o := 360) a1 (o0 1 (by decide))⟩, fr (o := 32) a2 (o0 2 (by decide))⟩,
      ⟨⟨fr (o := 320) b0 (o1 0 (by decide)), by rw [g8]; exact fr (o := 328) b1 (o1 1 (by decide))⟩, fr (o := 40) b2 (o1 2 (by decide))⟩,
      ⟨(hm.vregs _ _ hls 0 (by decide)).trans (v0.trans (o2 0 (by decide))), (hm.vregs _ _ hls 1 (by decide)).trans (v1.trans (o2 1 (by decide)))⟩, (hm.regs _ _ e2).trans (v2.trans (o2 2 (by decide)))⟩, T.lin.vec.2.1⟩
  refine table_walk_of (A := redT) (st := ⟨m, _⟩) H hk h.tail.act.turn.body.rbp hp wRed hrs ⟨n1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl trivial (allOf_mk fun p hp ↦ ?_) ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun p hp ↦ ?_) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, L, depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ .done _ (.inl (.inl ⟨hl.2.2, ?_⟩))⟩, ⟨8, L, depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ .done _ (.inl (.inr ⟨hl.2.2, ?_⟩))⟩, trivial⟩
  · rw [show redT.words = [fw 952 (.var 20), fw 320 (.var 21), fw 328 (.var 22), fw 160 (.var 23), fw 168 (.var 23), ⟨1, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨1, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩] ++
      nine.flatMap fun p ↦ (List.range 4).map fun t ↦ fw (p.2 + 8 * t) (.var (24 + 4 * p.1 + t)) from rfl] at hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact frame_in H hrs (.ofNat h.tail.lin.vec.1)
      · exact frame_in H hrs (.of h.const.1 rfl)
      · exact frame_in H hrs (.of h.const.2.1 rfl)
      · exact frame_in H hrs (.of h.const.2.2.1 rfl)
      · exact frame_in H hrs (.of h.const.2.2.2 rfl)
      · exact n2
      · exact n3
    · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have ht := List.mem_range.mp ht
      refine frame_in H hrs (.of (h.sums u hu t ht) ?_)
      exact congrArg BitVec.toNat ((congrArg (gh c vs) (Nat.add_assoc 24 (4 * u.1) t)).trans (far _ ((by decide : ∀ p ∈ nine, ∀ t < 4, 4 * p.1 + t < 36) u hu t ht)))
  · rw [show redT.bounds = frameBounds (constB ++ [(352, 16), (32, 16)] ++ nine.map fun p ↦ (p.2, 32)) ++ [alignFact 1 16] from rfl] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact frame_bounds H hrs (bs := constB ++ [(352, 16), (32, 16)] ++ nine.map fun p ↦ (p.2, 32)) (by decide) p hp
    rw [List.mem_singleton.mp hp]
    exact ProverAsm.Bus.X64.LayoutOf.Fn.align_ok (e := 4) (b := addrOf ".LCPI336_5") rfl (by decide) (by rw [show off (addrOf ".LCPI336_5") 0 = _ from BitVec.add_zero _]; exact n4)
  · have h0 : ¬ (Msg.tab d i).form.lin.length = 0 := of_decide_eq_true (hzero _ hl.2.1.1).symm
    obtain ⟨M, hb⟩ := key _ st1 hl rfl k1 s1
    exact ⟨M, hb, by omega⟩
  · have h0 := of_decide_eq_false (hzero _ hl.2.1.1).symm
    obtain ⟨M, -⟩ := key _ st1 hl rfl k1 s1
    rw [Decidable.not_not.mp h0] at M
    exact M

end

#guard_axioms reduce_large

end ProverAsm.Bus.X64.Table.Prove.Msg
