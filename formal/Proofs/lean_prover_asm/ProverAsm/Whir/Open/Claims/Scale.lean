module

public import ProverAsm.Whir.Open.Claims.Append
public import ProverAsm.Whir.Open.Target.Scale
import all ProverAsm.Whir.Open.Claims.Walks
import all ProverAsm.Whir.Open.Target.Scale
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Ring.Pre
import ProverAsm.Whir.Open.Target.Middle
import ProverAsm.Whir.X64.FoldRows.Out
import ProverAsm.Whir.X64.Ring.Phi
import ProverAsm.Heavy

/-!
# A claim's lanes' factors times its power (x86-64)

`scale_all`: from directive 2658 to 2731, the elements that the claim appended to the lanes' factors are each multiplied by the claim's power of the batching challenge. `Built.set_lane` is one element written.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverAsm.Whir.X64.FoldRows (xor64 clmul64 clmulhi64 add64 shr64 cl ch xo zS nibS shr60)
open ProverAsm.Whir.X64.Ring (redS redS_eval shuf_nib tabVecOk)
open ProverAsm.Field.Lanes
open ProverAsm.Whir.Open.Target (Lanes vec_two table_digits es_word align_ok)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks

@[expose] public section

/-- The coefficients' words, of the low (`cl`) or high (`ch`) halves of the six carry-less products. -/
def tc0 (f : Sym → Sym → Sym) : Sym := xo (xo (f (.var 32) (.var 24)) (xo (f (xo (.var 33) (.var 32)) (.var 28)) (f (.var 31) (.var 23)))) (f (.var 33) (.var 25))
def tc1 (f : Sym → Sym → Sym) : Sym := xo (f (xo (.var 32) (.var 31)) (.var 26)) (xo (f (xo (.var 33) (.var 32)) (.var 28)) (f (.var 31) (.var 23)))
def tc2 (f : Sym → Sym → Sym) : Sym := xo (f (xo (.var 33) (.var 31)) (.var 27)) (xo (f (.var 31) (.var 23)) (f (.var 32) (.var 24)))

/-- The product's words, as the code computes them. -/
def tcW (j : Nat) : Sym :=
  let t := [Sym.var 29, .var 30]
  match j with
  | 0 => redS (tc0 cl) (tc0 ch) (shufLaneSym t [shr60 (tc0 ch), shr60 (tc1 ch)] 0)
  | 1 => redS (tc1 cl) (tc1 ch) (shufLaneSym t [shr60 (tc0 ch), shr60 (tc1 ch)] 1)
  | _ => xo (xo (xo (tc2 cl) (shufLaneSym t [nibS (tc2 ch), nibS (tc2 ch)] 0)) (.bin .mul .W64 (zS (tc2 ch)) (.lit 8))) (zS (tc2 ch))

/-- The lanes' factors with the first `j` new ones multiplied. -/
def partLanes (a : OpenArgs) (i j : Nat) : Array E := scaled (rawLanes a i) (claimsAfter a i).2.1.size j (scaleAt a i)

/-- **Directive 2683**: the first `j` products are written. `lp`: the buffer of the lanes' factors. -/
structure AtScale [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (i : Nat) (b lp : BitVec 64) (j : Nat) (m : MachineData) : Prop where
  part : AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b (midTerms a i) (partLanes a i j).toList m
  vec : VecOfAt m.dmem (ofr m0 11864) lp 24 8 (EAt m.dmem) (partLanes a i j).toList
  rax : reg m .rax = off lp (24 * ((claimsAfter a i).2.1.size + j))
  rcx : reg m .rcx = off lp (24 * ((claimsAfter a i).2.1.size + 64))
  rbp : reg m .rbp = BitVec.ofNat 64 10
  mm0 : Lanes m .mm0 (lw0 (scaleAt a i)) (lw1 (scaleAt a i))
  mm1 : Lanes m .mm1 (lw2 (scaleAt a i)) (lw1 (scaleAt a i) ^^^ lw0 (scaleAt a i))
  mm2 : Lanes m .mm2 (lw0 (scaleAt a i) ^^^ lw2 (scaleAt a i)) (lw1 (scaleAt a i) ^^^ lw2 (scaleAt a i))
  mm10 : Lanes m .mm10 (BitVec.ofNat 64 tab0) (BitVec.ofNat 64 tab1)

end

public section

section
variable [Kraken.Labels] {env : Env} {c w : E} (h23 : env.vars 23 = lw0 c) (h24 : env.vars 24 = lw1 c) (h25 : env.vars 25 = lw2 c) (h26 : env.vars 26 = lw1 c ^^^ lw0 c) (h27 : env.vars 27 = lw0 c ^^^ lw2 c)
  (h28 : env.vars 28 = lw1 c ^^^ lw2 c) (h31 : env.vars 31 = lw0 w) (h32 : env.vars 32 = lw1 w) (h33 : env.vars 33 = lw2 w) (h29 : env.vars 29 = BitVec.ofNat 64 tab0) (h30 : env.vars 30 = BitVec.ofNat 64 tab1)
include h23 h24 h25 h26 h27 h28 h31 h32 h33 h29 h30

/-- **The product's words are its limbs.** -/
theorem tc_eval : (tcW 0).eval env = lw0 (w * c) ∧ (tcW 1).eval env = lw1 (w * c) ∧ (tcW 2).eval env = lw2 (w * c) := by
  have ht : VecOk env [.var 29, .var 30] tabVec := tabVecOk h29 h30
  have s60 : ∀ x : Sym, (shr60 x).eval env = x.eval env >>> 60 := fun x ↦ shr64 _ (by decide)
  have c0 : red ((tc0 cl).eval env) ((tc0 ch).eval env) = lw0 (w * c) := by
    simp only [tc0, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h23, h24, h25, h28, h31, h32, h33]
    rw [mul_c0]
    congr 1 <;> ac_rfl
  have c1 : red ((tc1 cl).eval env) ((tc1 ch).eval env) = lw1 (w * c) := by
    simp only [tc1, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h23, h26, h28, h31, h32, h33]
    rw [mul_c1]
    congr 1 <;> ac_rfl
  have c2 : red ((tc2 cl).eval env) ((tc2 ch).eval env) = lw2 (w * c) := by
    simp only [tc2, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h23, h24, h27, h31, h32, h33]
    rw [mul_c2]
    congr 1 <;> ac_rfl
  refine ⟨(redS_eval (shuf_nib (lm := [shr60 (tc0 ch), shr60 (tc1 ch)]) (j := 0) ht (by decide) (s60 (tc0 ch)))).trans c0, (redS_eval (shuf_nib (lm := [shr60 (tc0 ch), shr60 (tc1 ch)]) (j := 1) ht (by decide) (s60 (tc1 ch)))).trans c1, ?_⟩
  have hsh : (shufLaneSym [.var 29, .var 30] [nibS (tc2 ch), nibS (tc2 ch)] 0).eval env = spill ((tc2 ch).eval env >>> 60) := shuf_nib ht (by decide) ProverAsm.Whir.X64.FoldRows.nib_eval
  rw [← c2, red_asm]
  show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 ((tc2 cl).eval env) ((shufLaneSym [.var 29, .var 30] [nibS (tc2 ch), nibS (tc2 ch)] 0).eval env)) (BinOp.apply .mul .W64 ((zS (tc2 ch)).eval env) (BitVec.ofNat 64 8)))
    ((zS (tc2 ch)).eval env) = _
  rw [hsh, xor64, xor64, xor64, ProverAsm.Whir.X64.FoldRows.mul64, ProverX64V3Clmul.Pool.GPowers.mul8_eq]
  simp only [zS, Sym.eval, xor64, add64]
  ac_rfl

end

/-! ## The products on the model -/

theorem scaled_size (L : Array E) (lo j : Nat) (c : E) : (scaled L lo j c).size = L.size := Array.size_mapIdx

theorem scaled_zero (L : Array E) (lo : Nat) (c : E) : scaled L lo 0 c = L := by
  refine Array.ext (scaled_size ..) fun p h1 h2 ↦ ?_
  simp only [scaled, Array.getElem_mapIdx]
  exact ite_eq_right (by omega)

theorem scaled_get (L : Array E) (lo j : Nat) (c : E) (h : lo + j < L.size) : (scaled L lo j c).toList[lo + j]'(by rw [Array.length_toList, scaled_size]; exact h) = L[lo + j] := by
  simp only [scaled, Array.getElem_toList, Array.getElem_mapIdx]
  exact ite_eq_right (by omega)

/-- **One more product.** -/
theorem scaled_set (L : Array E) (lo j : Nat) (c : E) (h : lo + j < L.size) : (scaled L lo j c).toList.set (lo + j) (L[lo + j] * c) = (scaled L lo (j + 1) c).toList := by
  refine List.ext_getElem (by rw [List.length_set, Array.length_toList, Array.length_toList, scaled_size, scaled_size]) fun p h1 h2 ↦ ?_
  rw [List.getElem_set]
  simp only [scaled, Array.getElem_toList, Array.getElem_mapIdx]
  by_cases hp : lo + j = p
  · subst hp
    rw [ite_eq_left rfl, ite_eq_left (by omega)]
  · rw [ite_eq_right hp]
    by_cases h3 : lo ≤ p ∧ p < lo + j
    · rw [ite_eq_left h3, ite_eq_left (by omega)]
    · rw [ite_eq_right h3, ite_eq_right (by omega)]

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k i : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {b lp : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

/-- Two elements of a table have no byte in common. -/
theorem elem_off {p : BitVec 64} {s n i j t : Nat} (hw : p.toNat + s * n ≤ 2 ^ 64) (hi : i < n) (hj : j < n) (hij : i ≠ j) (ht : t < s) : ¬ InRange (off p (s * j)) s (off p (s * i + t)) := fun hx ↦ by
  obtain ⟨u, hu, he⟩ := range_ex hx
  rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at he
  have h1 : s * i + s ≤ s * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have h2 : s * j + s ≤ s * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have h3 := congrArg (fun x : BitVec 64 ↦ (x - p).toNat) he
  simp only [BitVec.add_comm p, BitVec.add_sub_cancel] at h3
  rw [natW (by omega), natW (by omega)] at h3
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have : s * i + s ≤ s * j := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
    omega
  · have : s * j + s ≤ s * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
    omega

/-- **One of the lanes' factors is written**, by a walk whose region 1 is its place. -/
theorem _root_.ProverAsm.Whir.Open.Built.set_lane (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (B : Built' σ' own x Te F more m) (hv : VecOfAt m.dmem (ofr m0 11864) lp 24 8 (EAt m.dmem) F) {p : Nat} (hp : p < F.length)
    {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} (hK : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own (vecBlock m.dmem (ofr m0 11864) 24) A g lf m m') (hr : (A.regions g)[1]? = some (off lp (24 * p), 24))
    (hsp : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int))) (hw : writesWithin lf.S [(1, 0, 24)] = true) {v : LeanVM.Parameters.E} (hnew : EAt m'.dmem (off lp (24 * p)) v) (hk : keepsWords [] more = true) :
    Built' σ' own x Te (F.set p v) more m' ∧ VecOfAt m'.dmem (ofr m0 11864) lp 24 8 (EAt m'.dmem) (F.set p v) ∧ OwnSame x m.dmem m'.dmem := by
  have hh : ∀ b ∈ vecBlock m.dmem (ofr m0 11864) 24, b ∈ own ∧ b ∉ x := fun b hb ↦ B.held (List.mem_append_right _ hb)
  obtain ⟨b, hb, hb1, hn, hs⟩ := elem_seen E B.mid.kept hv (fun b hb ↦ (hh b hb).1) hp (by decide)
  have hW : WritesIn A g (vecBlock m.dmem (ofr m0 11864) 24) [(1, 0, 24)] := fun q hq ↦ by
    obtain rfl := List.mem_singleton.mp hq
    refine .inr ⟨Nat.one_ne_zero, fun b' n hb' ↦ ?_⟩
    rw [hr] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    refine ⟨Nat.le_refl _, b, hb, fun q hq ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := range_ex hq
    rw [hb1, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  obtain ⟨k1, k2, k3⟩ := hK (o := 8) (f' := openFrame) _ hsp (Nat.add_comm _ _) hw hW
  have he : Eqs m.dmem m'.dmem (ofr m0 11864) 24 := Eqs.ofFrame k2.frame (by decide) (by decide)
  have hbe := vecBlock_same he 24
  have hnw := hv.2.2.2.2.2.1
  have hv' : VecOfAt m'.dmem (ofr m0 11864) lp 24 8 (EAt m'.dmem) (F.set p v) := by
    obtain ⟨⟨cap, h0, h1, h2⟩, h3, h4, h5, h6, h7, h8⟩ := id hv
    refine ⟨⟨cap, (he.mono (by decide)).usize h0, by rw [List.length_set]; exact h1, h2⟩, (he.sub (o := 8) (by decide)).usize h3, by rw [List.length_set]; exact (he.sub (o := 16) (by decide)).usize h4, h5, h6,
      by rw [List.length_set]; exact h7, fun j hj ↦ ?_⟩
    rw [List.length_set] at hj
    rw [List.getElem_set]
    by_cases e1 : p = j
    · subst e1
      rw [ite_eq_left rfl]
      exact hnew
    · rw [ite_eq_right e1]
      refine eAt_keep (fun t ht ↦ ?_) (h8 j hj)
      have hin : InRange b.1 b.2 (off lp (24 * j) + BitVec.ofNat 64 t) := by
        have : 24 * F.length ≤ b.2 := by
          rcases hv.held with h | ⟨b', hb', h', hn'⟩
          · omega
          · unfold vecBlock at hb hb'
            split at hb
            · exact absurd hb List.not_mem_nil
            · rename_i h0
              rw [ite_eq_right h0] at hb'
              rw [List.mem_singleton.mp hb, ← List.mem_singleton.mp hb']
              exact hn'
        rw [hb1, off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_lt' (by omega)
      refine k3 _ (B.mid.kept.own_stk E.home (hh b hb).1 hin) fun q hq _ b' n hb' hx ↦ ?_
      obtain rfl := List.mem_singleton.mp hq
      rw [hr] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact elem_off (by unfold NoWrap at hnw; exact hnw) hj hp (Ne.symm e1) ht hx
  refine ⟨B.set_lanes k1 (L := []) ⟨k2.frame, k2.held.sub fun b hb ↦ ?_, k2.state⟩ (by decide +kernel) (by decide +kernel) ⟨fun _ h _ ↦ h, fun b hb ↦ ?_, ?_, fun b hb ↦ .inl ?_⟩ ⟨lp, hv'⟩ (k2.words hk fun w hw ↦ B.mid.more w hw), hv',
    k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨B.mid.held b (List.mem_append_left _ hb), decide_eq_true fun h ↦ (hh b h).2 hb⟩⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
    exact List.mem_filter.mpr ⟨h1, decide_eq_true fun hx ↦ of_decide_eq_true h2 (List.mem_append_right _ hx)⟩
  · rw [hbe] at hb
    exact (List.mem_append.mp hb).elim (fun hb ↦ B.mid.held b (List.mem_append_left _ hb)) fun hb ↦ (hh b hb).1
  · rw [hbe]
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp B.busy_nodup).1, by unfold vecBlock; split <;> simp, fun b hb b' hb' he ↦ ?_⟩
    subst he
    exact (hh b hb').2 hb
  · rwa [hbe] at hb

/-- **The reduction's table** at a cut, and it is in no held block. -/
theorem tab_now (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ' lines own m) :
    Seen S m0 0 m.dmem (addrOf ".LCPI648_0", 16) ∧ (addrOf ".LCPI648_0").toNat % 16 = 0 ∧ WordAt m.dmem (addrOf ".LCPI648_0" + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 tab0).toNat ∧
      WordAt m.dmem (addrOf ".LCPI648_0" + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 tab1).toNat ∧ ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ InRange (addrOf ".LCPI648_0") 16 q := by
  have hro : (addrOf ".LCPI648_0", 16) ∈ openReadOnly := List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI648_0", shuffleA), List.mem_append_left _ List.mem_cons_self, rfl⟩))
  have ht := ((Ring.tables_at E.pre).2.1 (".LCPI648_0", shuffleA) (List.mem_append_left _ List.mem_cons_self)).1
  have Rr := ro_of E.pre E.img
  have hnow := fun q hq ↦ Rr.now E.home hk (q := q) ⟨_, hro, hq⟩
  have hb : ∀ i < 16, m.dmem.get? (addrOf ".LCPI648_0" + BitVec.ofNat 64 i) = some (shuffleA.getD i 0) := fun i hi ↦ by
    have hl : i < shuffleA.length := hi
    refine (hnow _ (inRange_lt' hi)).1.trans ((ht.1 i hl).trans ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    rfl
  refine ⟨⟨Nat.zero_lt_succ _, (Rr.off _ hro).1.1, fun i hi ↦ (hnow _ (inRange_lt' hi)).2.1, fun q hq ↦ (hnow q hq).2.2.2.2.2, fun i hi _ ↦ Nat.not_lt_zero i hi⟩, ht.2, ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi ↦ ?_,
    ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi ↦ ?_, fun b hb q h1 h2 ↦ ?_⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb i (by omega)]
    exact congrArg some (table_digits ⟨i, hi⟩).1
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb (8 + i) (by omega)]
    exact congrArg some (table_digits ⟨i, hi⟩).2
  · obtain ⟨f1, f2, -, -⟩ := Rr.free q ⟨_, hro, h2⟩
    rcases hk.own_src hb h1 with (hy | hy | ⟨i, hi, hy⟩) | ⟨r, hr, hy⟩
    · exact f1 hy
    · exact not_none_of_some (mapped_in (Rr.map _ hro) h2) hy
    · exact f2 (inRegions_append.mpr (.inl (line_region hi hy)))
    · exact f2 (inRegions_append.mpr (.inr ⟨r, List.mem_cons_of_mem _ hr, hy⟩))

/-- **The claim's power** is in the powers' block. -/
theorem power_now (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (B : Built' σ' own x Te F more m) (hi : i < a.rest.length) : pw ∈ own ∧ 24 * (i + 1) + 24 ≤ pw.2 ∧
    Seen S m0 16 m.dmem (off pw.1 (24 * (i + 1)), 24) ∧ ∀ l : Fin 3, WordAt m.dmem (off pw.1 (24 * (i + 1)) + BitVec.ofNat 64 (8 * l.val)) 8 ((scaleAt a i).limb l).lane.toNat := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨-, -, r3, -, r5⟩ := B.mid.room
  have hpl := powers_length a
  have hc : cw ≠ 0 := by omega
  have hp := B.mid.frees.held _ ((freed_mem (e := e) (pt := pt) (ct := ct)).2.2 hc)
  have h2 := r5 hc
  have hl : i + 1 < (openPowers a).length := by omega
  refine ⟨hp, by omega, clr_own E (kept_clr E.home (by omega) B.mid.kept) hp (by omega) (by decide), fun l ↦ ?_⟩
  have := es_word B.mid.powers hl l
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show scaleAt a i = (openPowers a)[i + 1] by unfold scaleAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl]
  exact this

theorem _root_.ProverAsm.Whir.Open.Seen.noArgs {n : Nat} {d : DataMem} {r : BitVec 64 × Nat} (h : Seen S m0 n d r) : Seen S m0 0 d r := ⟨h.pos, h.noWrap, h.map, h.stack, fun i hi _ ↦ Nat.not_lt_zero i hi⟩

/-- Three times an index, in bytes of words. -/
theorem three_eight (p : BitVec 64) (n : Nat) :
    BinOp.add.apply .W64 p (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 n) (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = off p (24 * n) := by
  rw [addW, mulW, addW, mulW, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, off, show (n + n * 2) * 8 = 24 * n by omega]

/-- **One product.** -/
theorem scale_step (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length) {j : Nat} (hj : j < 64) (h : AtScale rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b lp j st.data)
    (hpc : st.pc = Host.addrOf (k + 2683)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ((z.pc = Host.addrOf (k + 2731) ∧ j + 1 = 64) ∨ (z.pc = Host.addrOf (k + 2683) ∧ j + 1 < 64)) ∧ AtScale rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b lp (j + 1) z.data) st := by
  have hm : maxStackedClaims = 512 := rfl
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have B := h.part.built
  have hsz := (after_sizes (a := a) b1 (Nat.le_of_lt hi)).lanes
  have hraw : (rawLanes a i).size = (claimsAfter a i).2.1.size + 64 := by rw [rawLanes, (extendTable_getD _ _).1, laneF_length b1]; rfl
  generalize hz : (claimsAfter a i).2.1.size = sz at hsz hraw
  have hlen : (partLanes a i j).toList.length = sz + 64 := by rw [Array.length_toList, partLanes, scaled_size, hraw]
  have hp : sz + j < (partLanes a i j).toList.length := by omega
  have hw0 : (partLanes a i j).toList[sz + j] = (rawLanes a i)[sz + j] := by simp only [partLanes, hz]; exact scaled_get _ _ _ _ (by omega)
  have hv := h.vec
  have hh : ∀ b ∈ vecBlock st.data.dmem (ofr m0 11864) 24, b ∈ own := fun b hb ↦ (B.held (List.mem_append_right _ hb)).1
  obtain ⟨-, -, -, -, hs⟩ := elem_seen E B.mid.kept hv hh hp (by decide)
  have hnw := hv.2.2.2.2.2.1
  rw [hlen] at hnw
  unfold NoWrap at hnw
  have hel := hv.2.2.2.2.2.2 _ hp
  rw [hw0] at hel
  generalize (rawLanes a i)[sz + j] = w at hel hw0
  have hes : EsAt st.data.dmem (off lp (24 * (sz + j))) [w] := ⟨hs.noWrap, by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hel⟩
  have hw := fun l ↦ es_word hes (i := 0) (by simp) l
  obtain ⟨e0, x0, y0, u0, u0a, u0b⟩ := h.mm0
  obtain ⟨e1, x1, y1, u1, u1a, u1b⟩ := h.mm1
  obtain ⟨e2, x2, y2, u2, u2a, u2b⟩ := h.mm2
  obtain ⟨e3, x3, y3, u3, u3a, u3b⟩ := h.mm10
  have hpart := h.part
  generalize hc : scaleAt a i = c at u0a u0b u1a u1b u2a u2b
  let g := ghosts m0 openFrame [off lp (24 * (sz + j)), off lp (24 * (sz + 64)), b, BitVec.ofNat 64 10, a.stackVec, lw0 c, lw1 c, lw2 c, lw1 c ^^^ lw0 c, lw0 c ^^^ lw2 c, lw1 c ^^^ lw2 c, BitVec.ofNat 64 tab0, BitVec.ofNat 64 tab1, lw0 w, lw1 w, lw2 w]
  have hrs : tS.regions g = frameReg m0 openFrame 16 :: [(off lp (24 * (sz + j)), 24)] := rfl
  have hev := tc_eval (env := tS.envAt k g st.data) (c := c) (w := w) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hst : ∀ z cs stp, (⟨cs, wS.S0, stp⟩ : Leaf).Holds (tS.envAt k g st.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own (vecBlock st.data.dmem (ofr m0 11864) 24) tS g ⟨cs, wS.S0, stp⟩ st.data z.data →
      AtScale rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b lp (j + 1) z.data := fun z cs stp hl hK ↦ by
    have k0 := go_word' hl (r := 1) (o := 0) rfl (tcW 0) (by dsimp only; decide +kernel) hev.1
    have k1 := go_word' hl (r := 1) (o := 8) rfl (tcW 1) (by dsimp only; decide +kernel) hev.2.1
    have k2 := go_word' hl (r := 1) (o := 16) rfl (tcW 2) (by dsimp only; decide +kernel) hev.2.2
    have hnew : EAt z.data.dmem (off lp (24 * (sz + j))) (w * c) := ProverAsm.Whir.X64.FoldRows.eAt_of_limbs fun l ↦ by
      match l with
      | 0 => exact usizeAt_of_wordAt k0 (BitVec.isLt _)
      | 1 => exact usizeAt_of_wordAt k1 (BitVec.isLt _)
      | 2 => exact usizeAt_of_wordAt k2 (BitVec.isLt _)
    obtain ⟨n1, n2, n3⟩ := B.set_lane E hv hp hK rfl (by dsimp only; decide +kernel) (by dsimp only; decide +kernel) hnew rfl
    have es : (partLanes a i j).toList.set (sz + j) (w * c) = (partLanes a i (j + 1)).toList := by
      have := scaled_set (rawLanes a i) sz j c (by omega)
      simp only [partLanes, hz, hc]
      rw [← this]
      congr 2
      rw [← hw0]
      simp only [partLanes, hz]
      exact scaled_get _ _ _ _ (by omega)
    rw [es] at n1 n2
    refine ⟨⟨n1, fun l hl' ↦ facs_same (b := (b, 32 * a.μ)) n3 List.mem_cons_self (by rw [facs_length] at hl'; simp only; omega) (hpart.facs l hl'), hpart.align, go_reg hl .rbx (.var 20) (by dsimp only; decide +kernel) rfl, go_reg hl .r15 (.var 22) (by dsimp only; decide +kernel) rfl⟩,
      n2, go_reg hl .rax (.ptr 1 24) (by dsimp only; decide +kernel) ?_, go_reg hl .rcx (.var 19) (by dsimp only; decide +kernel) (by rw [hz]; rfl), go_reg hl .rbp (.var 21) (by dsimp only; decide +kernel) rfl,
      hc ▸ ⟨_, _, _, hl.1.vregs .mm0 [.var 23, .var 24] (by dsimp only; decide +kernel), rfl, rfl⟩, hc ▸ ⟨_, _, _, hl.1.vregs .mm1 [.var 25, .var 26] (by dsimp only; decide +kernel), rfl, rfl⟩,
      hc ▸ ⟨_, _, _, hl.1.vregs .mm2 [.var 27, .var 28] (by dsimp only; decide +kernel), rfl, rfl⟩, ⟨_, _, _, hl.1.vregs .mm10 [.var 29, .var 30] (by dsimp only; decide +kernel), rfl, rfl⟩⟩
    show off (off lp (24 * (sz + j))) 24 = _
    rw [off_off, hz, show 24 * (sz + j) + 24 = 24 * (sz + (j + 1)) by omega]
  have hcond : CmpOp.eq.apply .W64 (off lp (24 * (sz + j)) + BitVec.ofInt 64 24) (off lp (24 * (sz + 64))) = decide (j + 1 = 64) := by
    rw [eqW]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h : off (off lp (24 * (sz + j))) 24 = off lp (24 * (sz + 64)) := h
      rw [off_off] at h
      have := congrArg (fun x : BitVec 64 ↦ (x - lp).toNat) h
      simp only [off, BitVec.add_comm lp, BitVec.add_sub_cancel] at this
      rw [natW (by omega), natW (by omega)] at this
      omega
    · show off (off lp (24 * (sz + j))) 24 = off lp (24 * (sz + 64))
      rw [off_off]
      congr 1
      omega
  refine built_go E B (vecBlock st.data.dmem (ofr m0 11864) 24) hh wS hrs ⟨hs, trivial⟩ (List.pairwise_singleton _ _) hpc rfl
    ⟨h.rax.trans (by rw [hz]; exact (int0 _).symm), h.rcx.trans (by rw [hz]; rfl), h.part.rbx, h.rbp, h.part.r15, trivial⟩ ⟨hw 0, hw 1, hw 2, trivial⟩ trivial trivial
    ⟨vec_two u0 u0a.symm u0b.symm, vec_two u1 u1a.symm u1b.symm, vec_two u2 u2a.symm u2b.symm, vec_two u3 u3a.symm u3b.symm, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr
    ⟨fun z hl hz' hK ↦ .done _ ⟨hz', .inr ⟨hl.2.2, ?_⟩, hst z _ _ hl hK⟩, fun z hl hz' hK ↦ .done _ ⟨hz', .inl ⟨hl.2.2, ?_⟩, hst z _ _ hl hK⟩, trivial⟩
  · have h1 := hl.2.1.1
    have h2 : (!CmpOp.eq.apply .W64 (off lp (24 * (sz + j)) + BitVec.ofInt 64 24) (off lp (24 * (sz + 64)))) = true := h1
    rw [hcond] at h2
    have := of_decide_eq_false ((Bool.not_eq_true' _).mp h2)
    omega
  · have h1 := hl.2.1.1
    have h2 : (!CmpOp.eq.apply .W64 (off lp (24 * (sz + j)) + BitVec.ofInt 64 24) (off lp (24 * (sz + 64)))) = false := h1
    rw [hcond] at h2
    exact of_decide_eq_true (by simpa using h2)

/-- **All products**, from directive 2658 to 2731: the lanes' factors are those after claim `i`. -/
theorem scale_all (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length)
    (h : AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b (midTerms a i) (rawLanes a i).toList st.data) (r12 : reg st.data .r12 = BitVec.ofNat 64 (claimsAfter a i).2.1.size) (rbp : reg st.data .rbp = BitVec.ofNat 64 10)
    (hpc : st.pc = Host.addrOf (k + 2658)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 2731) ∧ AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b (midTerms a i) (claimsAfter a (i + 1)).2.1.toList z.data ∧ reg z.data .rbp = BitVec.ofNat 64 10) st := by
  have hm : maxStackedClaims = 512 := rfl
  have hF : openFrame = 18056 := rfl
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have B := h.built
  have hsz := (after_sizes (a := a) b1 (Nat.le_of_lt hi)).lanes
  have hraw : (rawLanes a i).size = (claimsAfter a i).2.1.size + 64 := by rw [rawLanes, (extendTable_getD _ _).1, laneF_length b1]; rfl
  generalize hz : (claimsAfter a i).2.1.size = sz at hsz hraw r12
  obtain ⟨lp, hv⟩ := id B.lanes
  have w1 := wordAt_of_usizeAt hv.2.1
  have w2 := wordAt_of_usizeAt hv.2.2.1
  rw [ofr_off] at w1 w2
  rw [Array.length_toList, hraw] at w2
  let g := ghosts m0 openFrame [b, BitVec.ofNat 64 10, BitVec.ofNat 64 sz, BitVec.ofNat 64 (sz + 64), a.stackVec, BitVec.ofNat 64 i, BitVec.ofNat 64 a.rest.length]
  have hrs : tZa.regions g = frameReg m0 openFrame 16 :: [] := rfl
  have ce : CmpOp.eq.apply .W64 (BitVec.ofNat 64 sz) (BitVec.ofNat 64 (sz + 64)) = false := by rw [eqN (by omega) (by omega)]; exact decide_eq_false (by omega)
  have cu : CmpOp.ult.apply .W64 (BitVec.ofNat 64 sz) (BitVec.ofNat 64 (sz + 64)) = true := by rw [ultN (by omega) (by omega)]; exact decide_eq_true (by omega)
  have ci : CmpOp.ult.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 a.rest.length) = true := by rw [ultN (by omega) (by omega)]; exact decide_eq_true hi
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wZa hrs trivial .nil hpc rfl ⟨h.rbx, rbp, r12, trivial⟩
    ⟨word_in (n := 16) (o := 11880) w2 (natW (by omega)), word_in (n := 16) (B.late (o := 16) (v := a.stackVec.toNat) (by simp [openLate])) rfl, word_in (n := 16) (B.word (o := 32) (v := i) (by simp [claimWords])) (natW (by omega)),
      word_in (n := 16) (B.late (o := 18064) (v := a.rest.length) (by simp [openLate])) (natW (by omega)), trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial, trivial, trivial, trivial⟩ hr ⟨fun z hl _ _ ↦ ?_, fun z hl _ _ ↦ absurd (ce.symm.trans hl.2.1.1) (by decide), fun z hl _ _ ↦ ?_, fun z hl hz' hK ↦ ?_, trivial⟩
  · have h1 : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 sz) (BitVec.ofNat 64 (sz + 64)) && !CmpOp.eq.apply .W64 (BitVec.ofNat 64 sz) (BitVec.ofNat 64 (sz + 64))) = true := hl.2.1.1
    rw [cu] at h1
    exact absurd h1 (by simp)
  · have h1 : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 a.rest.length)) = true := hl.2.1.1
    rw [ci] at h1
    exact absurd h1 (by decide)
  have B2 := B.leaf (more' := claimWords a pw i) hK (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h)
  obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (fun _ h ↦ (nomatch h))
  have hbo : (b, 32 * a.μ) ∈ own := B.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hfac : ∀ j (h : j < (facs a i).length), FactorAt z.data.dmem (off b (32 * j)) (facs a i)[j] := fun j hj ↦
    facs_same (b := (b, 32 * a.μ)) k2.held (List.mem_filter.mpr ⟨hbo, by simp⟩) (by rw [facs_length] at hj; simp only; omega) (h.facs j hj)
  have rdx := go_reg hl .rdx (.var 21) (by decide +kernel) rfl
  have rdi := go_reg hl .rdi (.var 23) (by decide +kernel) rfl
  have r12' := go_reg hl .r12 (.var 20) (by decide +kernel) rfl
  have rbx := go_reg hl .rbx (.var 18) (by decide +kernel) rfl
  have rbp' := go_reg hl .rbp (.var 19) (by decide +kernel) rfl
  have r15 := go_reg hl .r15 (.var 22) (by decide +kernel) rfl
  have hpc2 : z.pc = Host.addrOf (k + 2666) := hl.2.2
  clear hl hK
  -- The products' loop.
  obtain ⟨lp', hv2⟩ := id B2.lanes
  have w3 := wordAt_of_usizeAt hv2.2.1
  rw [ofr_off] at w3
  obtain ⟨p1, p2, p3, p4⟩ := power_now E B2 hi
  obtain ⟨t1, t2, t3, t4, t5⟩ := tab_now E B2.mid.kept
  have hpw := (own_live B2.mid.kept p1)
  have hpn : pw.1.toNat + 24 < 2 ^ 64 := by have := hpw.2.2.2.2.2; omega
  let c := scaleAt a i
  let g2 := ghosts m0 openFrame [off pw.1 (24 * (i + 1)), addrOf ".LCPI648_0", BitVec.ofNat 64 (sz + 64), BitVec.ofNat 64 i, BitVec.ofNat 64 sz, b, BitVec.ofNat 64 10, a.stackVec, lp', off pw.1 24, lw0 c, lw1 c, lw2 c, BitVec.ofNat 64 tab0, BitVec.ofNat 64 tab1]
  have hrs2 : tZ.regions g2 = frameReg m0 openFrame 0 :: [(off pw.1 (24 * (i + 1)), 24), (addrOf ".LCPI648_0", 16)] := rfl
  refine built_go (N := 0) E B2 [] (fun _ hb ↦ (nomatch hb)) wZ hrs2 ⟨p3.noArgs, t1, trivial⟩ (List.pairwise_pair.mpr (Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) p3.noWrap t1.noWrap fun q h1 h2 ↦ t5 _ p1 q ?_ h2)) hpc2 rfl
    ⟨rdx, rdi, r12', rbx, rbp', r15, trivial⟩ ⟨word_in (n := 0) (o := 11872) w3 rfl, word_in (n := 0) (B2.word (o := 144) (v := pw.1.toNat + 24) (by simp [claimWords, loopWords])) (toNat_add_ofNat _ _ hpn), p4 0, p4 1, p4 2, t3, t4, trivial⟩
    ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial ⟨align_ok t2, trivial⟩ ⟨trivial, trivial⟩ hz' ⟨fun y hl hy hK ↦ ?_, trivial⟩
  · obtain ⟨t, ht, rfl⟩ := range_ex h1
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  · refine (three_eight (off pw.1 24) i).trans ?_
    rw [off_off, show 24 + 24 * i = 24 * (i + 1) by omega]
    exact (int0 _).symm
  have B3 := B2.leaf (more' := claimWords a pw i) hK (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h)
  obtain ⟨-, k3, -⟩ := hK (o := 8) (f' := openFrame) [] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (fun _ h ↦ (nomatch h))
  have he3 : Eqs z.data.dmem y.data.dmem (ofr m0 11864) 24 := Eqs.ofFrame k3.frame (by decide +kernel) (by decide)
  have hv3 : VecOfAt y.data.dmem (ofr m0 11864) lp' 24 8 (EAt y.data.dmem) (rawLanes a i).toList :=
    vec_keep_plain hv2 he3 (k3.held.sub fun b hb ↦ List.mem_filter.mpr ⟨(B2.held (List.mem_append_right _ hb)).1, rfl⟩) fun _ _ h hx ↦ eAt_keep h hx
  have e0 : partLanes a i 0 = rawLanes a i := scaled_zero _ _ _
  have hfirst : AtScale rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b lp' 0 y.data := by
    refine ⟨⟨e0 ▸ B3, fun j hj ↦ facs_same (b := (b, 32 * a.μ)) k3.held (List.mem_filter.mpr ⟨hbo, rfl⟩) (by rw [facs_length] at hj; simp only; omega) (hfac j hj), h.align, go_reg hl .rbx (.var 23) (by decide +kernel) rfl, go_reg hl .r15 (.var 25) (by decide +kernel) rfl⟩,
      e0 ▸ hv3, go_reg hl .rax (.bin .add .W64 (.var 26) (.bin .mul .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))) (.lit 8))) (by decide +kernel) ((three_eight lp' sz).trans (by rw [hz]; rfl)),
      go_reg hl .rcx (.bin .add .W64 (.var 26) (.bin .mul .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 8))) (by decide +kernel) ((three_eight lp' (sz + 64)).trans (by rw [hz])), go_reg hl .rbp (.var 24) (by decide +kernel) rfl,
      ⟨_, _, _, hl.1.vregs .mm0 [.var 28, .var 29] (by decide +kernel), rfl, rfl⟩, ⟨_, _, _, hl.1.vregs .mm1 [.var 30, .bin .xor .W64 (.var 29) (.var 28)] (by decide +kernel), rfl, xor64 _ _⟩,
      ⟨_, _, _, hl.1.vregs .mm2 [.bin .xor .W64 (.var 30) (.var 28), .bin .xor .W64 (.var 30) (.var 29)] (by decide +kernel), (xor64 _ _).trans (BitVec.xor_comm _ _), (xor64 _ _).trans (BitVec.xor_comm _ _)⟩, ⟨_, _, _, hl.1.vregs .mm10 [.var 31, .var 32] (by decide +kernel), rfl, rfl⟩⟩
  have loop : ∀ n j, 64 - j = n → j < 64 → ∀ y, Reaches s0 y → y.pc = Host.addrOf (k + 2683) → AtScale rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b lp' j y.data →
      Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 2731) ∧ AtScale rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b lp' 64 z.data) y := fun n ↦ by
    induction n with
    | zero => exact fun j h1 h2 ↦ absurd h1 (by omega)
    | succ n ih =>
      intro j h1 h2 y hy hpy h
      refine (scale_step E hn hi h2 h hpy hy).bind fun z ⟨hz, hx, h'⟩ ↦ ?_
      rcases hx with ⟨hpz, he⟩ | ⟨hpz, hlt⟩
      · exact .done _ ⟨hz, hpz, he ▸ h'⟩
      · exact ih (j + 1) (by omega) hlt z hz hpz h'
  refine (loop _ 0 rfl (by decide) y hy hl.2.2 hfirst).mono fun u ⟨u1, u2, u3⟩ ↦ ⟨u1, u2, ?_, u3.rbp⟩
  have el : (claimsAfter a (i + 1)).2.1 = partLanes a i 64 := by rw [claimsAfter_succ hi]; simp only [partLanes, rawLanes, laneF_length b1]; rfl
  rw [el]
  exact u3.part

end

#guard_axioms scale_step
#guard_axioms scale_all

end ProverAsm.Whir.Open.Claims
