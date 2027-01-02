module

public import ProverX64V3Clmul.Whir.Slots.Seg
import ProverAsm.Heavy

/-!
# Terms with a lookup at a computed word

`nfA` reads the reduction's table only at the top nibble of a place. `nfG` reads it also at that of a word that the stretch computed.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Whir.Slots
open ProverAsm.Field.Lanes (tabV4)
open ProverAsm.FieldE (gSpillOf)
open ProverX64V3Clmul.KeccakGkr.RowsSums

@[expose] public section

mutual
/-- A word `x >>> 60` inside a symbolic word. -/
def topIn : Sym → Option (Sym × Sym)
  | .bin op w a b => match topOf (.bin op w a b) with
    | some x => some (.bin op w a b, x)
    | none => match topIn a with
      | some r => some r
      | none => topIn b
  | .un _ _ a => topIn a
  | .ite c a b => match topInB c with
    | some r => some r
    | none => match topIn a with
      | some r => some r
      | none => topIn b
  | _ => none
def topInB : SBool → Option (Sym × Sym)
  | .cmp _ _ a b => match topIn a with
    | some r => some r
    | none => topIn b
  | .not a => topInB a
  | .and a b => match topInB a with
    | some r => some r
    | none => topInB b
  | _ => none
end

/-- The table's lookup by `x >>> 60`: the word `x`. -/
def lookB (s : Sym) : Option Sym := match topIn s with
  | some (m, x) => if topOf m = some x ∧ (List.range 4).any (fun j ↦ s = shufLaneSym tabV4 [m, m, m, m] j) then some x else none
  | none => none

/-- The terms of a word that `nfA` reads or that is a lookup. -/
def nfL (e : Loc → Option (List Term)) (s : Sym) : Option (List Term) := match nfA e s with
  | some l => some l
  | none => (lookB s).bind fun x ↦ (nfA e x).bind fun l ↦ if l.all (fun t ↦ t.1 = 0) then some (l.map fun t ↦ (65, t.2)) else none

/-- The terms of a symbolic word, a sum of words that `nfL` reads. -/
def nfG (e : Loc → Option (List Term)) : Sym → Option (List Term)
  | .bin op w a b => if op = .xor ∧ w = .W64 then match nfG e a, nfG e b with
      | some l, some l' => some (addT l l')
      | _, _ => none
    else nfL e (.bin op w a b)
  | s => nfL e s

end

public section

theorem lookB_sound [Kraken.Labels] {env : Env} {s x : Sym} (h : lookB s = some x) : s.eval env = gSpillOf (x.eval env >>> 60) := by
  unfold lookB at h
  split at h
  · rename_i m g' _
    split at h
    · rename_i hc
      cases h
      obtain ⟨h1, h2⟩ := hc
      obtain ⟨j, hj, h2⟩ := List.any_eq_true.mp h2
      have hj := List.mem_range.mp hj
      rw [of_decide_eq_true h2]
      have hm := topOf_sound (env := env) h1
      let M : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun _ ↦ m.eval env) (by decide)
      have hl : ∀ k < 4, lane64 M k = m.eval env := fun k hk ↦
        lane64_ofLanes .W256 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
      have hM : VecOk env [m, m, m, m] M := fun k hk ↦ by
        have hk : k < 4 := by omega
        rw [hl k hk]
        interval_cases k <;> rfl
      have hlt : (m.eval env).toNat < 16 := by
        rw [hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have := (x.eval env).isLt
        omega
      rw [ProverAsm.Field.Lanes.shuf_spill4 hM hj (hl j hj) hlt, hm]
      rfl
    · cases h
  · cases h

theorem nfL_sound [Kraken.Labels] {env : Env} {b : Nat → BitVec 64} {e : Loc → Option (List Term)} (he : ∀ g l, e g = some l → g.sym.eval env = den b l) {s : Sym} {l : List Term}
    (h : nfL e s = some l) : s.eval env = den b l := by
  unfold nfL at h
  split at h
  · rename_i l1 h1
    cases h
    exact nfA_sound he h1
  · obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l1, h2, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hp
      cases h
      rw [lookB_sound h1, nfA_sound he h2, den_map_op _ _ hp]
      rfl
    · cases h

theorem nfG_sound [Kraken.Labels] {env : Env} {b : Nat → BitVec 64} {e : Loc → Option (List Term)} (he : ∀ g l, e g = some l → g.sym.eval env = den b l) :
    ∀ {s : Sym} {l : List Term}, nfG e s = some l → s.eval env = den b l
  | .bin op w x y, l, h => by
    unfold nfG at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      split at h
      · rename_i l1 l2 h1 h2
        cases h
        rw [den_addT, ← nfG_sound he h1, ← nfG_sound he h2]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      · cases h
    · exact nfL_sound he h
  | .lit _, _, h | .reg _, _, h | .var _, _, h | .ptr _ _, _, h | .label _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h | .vreg _ _, _, h | .un _ _ _, _, h
  | .tern _ _ _ _ _, _, h | .ite _ _ _, _, h => nfL_sound he h

end

end ProverAsm.Bus.X64.Table.Small
