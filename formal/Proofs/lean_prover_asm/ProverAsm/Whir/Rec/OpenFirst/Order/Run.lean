module

public import ProverAsm.Whir.Rec.OpenFirst.Order.Sort
public import ProverAsm.Whir.Rec.OpenFirst.Order.Dedup
import all ProverAsm.Whir.Rec.OpenFirst.Order.Checks
import ProverAsm.Heavy

/-!
# The opened leaves are sorted and made unique: the loops
-/

namespace ProverAsm.Whir.Rec.OpenFirst.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.Groups (Cx F79 F261 F210 FI FIns FPrev FPut F237 FD F139 F158 F177 F186 F189 F110 Base pn bl elt_eval p_lt put1 after after0 wrote1 read1 has_lt AtC)
open ProverX64V3Clmul.Whir.Open
open ProverAsm.Runtime hiding setAt setAt_ne byteOf
open ProverAsm.Commit.X64.Rows (setAt Kept)
open ProverX64V3Clmul.KeccakGkr.RowsSums hiding Cx
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

public section

/-! ## The loops -/

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {st : MachineState}

/-- The second number of a pair finds its place. -/
theorem r7168 (hp : Placed code k) (hv : Here x v) {s u : Nat} : ∀ h F st, AtC x k v c7168 (FIns v 1 s h u F) st →
    Eventually (step1 Host.exe) (fun st' ↦ ∃ h F, AtC x k v c7135 (FPut v 1 s h u F) st') st
  | 0, _, _, ⟨_, H⟩ => absurd H.p.h0 (by decide)
  | h + 1, _, _, ⟨_, H⟩ => (s7168 hp hv H).bind fun st' h' ↦ by
    rcases h' with h' | ⟨-, g', h'⟩
    · exact .done _ ⟨_, _, h'⟩
    · exact (s7173 hp hv h').bind fun st2 h2 ↦ h2.elim (r7168 hp hv h _ st2) fun h2 ↦ .done _ ⟨_, _, h2⟩

/-- The first number of a pair finds its place. -/
theorem r7148 (hp : Placed code k) (hv : Here x v) {s u : Nat} : ∀ h F st, h ≤ s → AtC x k v c7148 (FIns v 0 s h u F) st →
    Eventually (step1 Host.exe) (fun st' ↦ ∃ h F, AtC x k v c7160 (F237 v s h u F) st') st
  | 0, _, _, _, ⟨_, H⟩ => absurd H.p.h0 (by decide)
  | h + 1, _, _, hs, ⟨_, H⟩ => (s7148 hp hv H).bind fun st' h' ↦ by
    rcases h' with h' | ⟨-, g', h'⟩
    · exact .done _ ⟨_, _, h'⟩
    · exact (s7153 hp hv h' (by omega)).bind fun st2 h2 ↦ h2.elim (r7148 hp hv h _ st2 (by omega)) fun h2 ↦ .done _ ⟨_, _, h2⟩

/-- The numbers are sorted. -/
abbrev Sorted (x : Fx) (k : Nat) (v : Cx) (st : MachineState) : Prop := ∃ F, AtC x k v c7069 (F139 v 1 F) st

theorem r7142 (hp : Placed code k) (hv : Here x v) : ∀ m s F st, v.n - s ≤ m → AtC x k v c7142 (F210 v s F) st → Eventually (step1 Host.exe) (Sorted x k v) st
  | 0, s, F, st, hm, ⟨g, h⟩ => by have := h.p.lt; omega
  | m + 1, s, F, st, hm, ⟨g, h⟩ => by
    have hlt := h.p.lt
    have last : ∀ {h u F} st', AtC x k v c7135 (FPut v 1 s h u F) st' → Eventually (step1 Host.exe) (Sorted x k v) st' := fun {h u F} st' ⟨g', h'⟩ ↦
      (s7135 hp hv h').bind fun st2 h2 ↦ h2.elim (r7142 hp hv m (s + 2) _ st2 (by omega)) fun h2 ↦ .done _ ⟨_, h2⟩
    have second : ∀ {h u F} st', AtC x k v c7168 (FIns v 1 s h u F) st' → Eventually (step1 Host.exe) (Sorted x k v) st' := fun {h u F} st' h' ↦
      (r7168 hp hv h F st' h').bind fun st2 ⟨_, _, h2⟩ ↦ last st2 h2
    refine (s7142 hp hv h).bind fun st' h' ↦ ?_
    rcases h' with h' | h' | h' | ⟨-, h'⟩
    · refine (r7148 hp hv s F st' (Nat.le_refl _) h').bind fun st2 ⟨_, _, g2, h2⟩ ↦ (s7160 hp hv h2).bind fun st3 h3 ↦ ?_
      rcases h3 with h3 | h3 | h3
      · exact second st3 h3
      · exact r7142 hp hv m (s + 2) _ st3 (by omega) h3
      · exact .done _ ⟨_, h3⟩
    · exact second st' h'
    · exact r7142 hp hv m (s + 2) _ st' (by omega) h'
    · exact .done _ ⟨_, h'⟩

/-- All is done. -/
abbrev Done (x : Fx) (k : Nat) (v : Cx) (st : MachineState) : Prop := ∃ w F G, AtC x k v c7102 (F110 v w F G) st

theorem r7109 (hp : Placed code k) (hv : Here x v) (hn : v.n < 2 ^ 60) : ∀ m w a F G st, v.n - a ≤ m → AtC x k v c7109 (F177 v w a F G) st → Eventually (step1 Host.exe) (Done x k v) st
  | 0, w, a, F, G, st, hm, ⟨g, h⟩ => by have := h.p.lt; omega
  | m + 1, w, a, F, G, st, hm, ⟨g, h⟩ => by
    have hlt := h.p.lt
    have last : ∀ {w G} st', AtC x k v c7123 (F186 v 1 w a F G) st' → Eventually (step1 Host.exe) (Done x k v) st' := fun {w G} st' ⟨g', h'⟩ ↦
      (s7123 hp hv hn h').bind fun st2 h2 ↦ h2.elim (fun h2 ↦ .done _ ⟨_, _, _, h2⟩) (r7109 hp hv hn m _ (a + 2) F _ st2 (by omega))
    refine (s7109 hp hv hn h).bind fun st' h' ↦ ?_
    rcases h' with ⟨g', h'⟩ | h' | h' | h'
    · refine (s7117 hp hv h').bind fun st2 ⟨g2, h2⟩ ↦ (s7120 hp hv hn h2).bind fun st3 h3 ↦ ?_
      rcases h3 with h3 | h3 | h3
      · exact .done _ ⟨_, _, _, h3⟩
      · exact r7109 hp hv hn m _ (a + 2) F _ st3 (by omega) h3
      · exact last st3 h3
    · exact .done _ ⟨_, _, _, h'⟩
    · exact r7109 hp hv hn m _ (a + 2) F _ st' (by omega) h'
    · exact last st' h'

theorem r7069 (hp : Placed code k) (hv : Here x v) (hn : v.n < 2 ^ 60) : ∀ m i F st, v.n - i ≤ m → AtC x k v c7069 (F139 v i F) st → Eventually (step1 Host.exe) (Done x k v) st
  | 0, i, F, st, hm, ⟨g, h⟩ => by have := h.p.lt; omega
  | m + 1, i, F, st, hm, ⟨g, h⟩ => by
    have hlt := h.p.lt
    refine (s7069 hp hv hn h).bind fun st' h' ↦ ?_
    rcases h' with h' | h' | ⟨g', h'⟩ | ⟨w, h'⟩
    · exact r7069 hp hv hn m (i + 1) F st' (by omega) h'
    · exact r7109 hp hv hn _ _ _ _ _ st' (Nat.le_refl _) h'
    · refine (s7087 hp hv hn h').bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨_, _, h2⟩ | ⟨_, _, h2⟩
      · exact r7109 hp hv hn _ _ _ _ _ st2 (Nat.le_refl _) h2
      · exact .done _ ⟨_, _, _, h2⟩
    · exact .done _ ⟨_, _, _, h'⟩

end

end


end ProverAsm.Whir.Rec.OpenFirst.Order
