module

public import ProverX64V3Clmul.Whir.Open.Groups.Dedup
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Enter
public import ProverX64V3Clmul.Whir.Sorts.Contract
public import ProverX64V3Clmul.Whir.Ends
import ProverAsm.Heavy

/-!
# `CutTree::groups` meets its contract

`groupsStage`: its one call that may be refused, the block's `malloc`. `groups_named`: a run returns with the groups, or that call was refused. `groups_spec`: the same without the call's name.
-/

namespace ProverX64V3Clmul.Whir.Open.Groups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Commit.X64.Rows (setAt Kept)
open ProverX64V3Clmul.Commit.CutTreeGroups (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- **The calls of `groups` that may be refused**, its code at `k`. -/
def groupsStage [Host] (k : Nat) : Stage := allocStage k [("malloc", 16)]

/-- After `malloc`: the block, or none. -/
structure F17 [Host] (v : Cx) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) : Prop where
  base : Base { v with p := g 19 } g
  g4 : g 4 = BitVec.ofNat 64 v.c
  g20 : g 20 = BitVec.ofNat 64 (8 * v.n)
  got : (g 19 = 0 ∧ new = [] ∧ Host.refuses) ∨ (g 19 ≠ 0 ∧ (g 19).toNat % 8 = 0 ∧ new = [(g 19, 8 * v.n)])

end

public section

/-! ## The loops -/

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {st : MachineState}

/-- The numbers are copied. -/
abbrev Copied (x : Fx) (k : Nat) (v : Cx) (st : MachineState) : Prop := AtC x k v c79 (F79 v) st ∨ ∃ w F G, AtC x k v c110 (F110 v w F G) st

theorem r101 (hp : Placed code k) (hv : Ok' x v) (hn : v.n < 2 ^ 60) : ∀ m i st, v.n - i = m → AtC x k v c101 (F101 v i) st → Eventually (step1 Host.exe) (Copied x k v) st
  | 0, i, st, hm, ⟨g, h⟩ => by have := h.p.lt; omega
  | m + 1, i, st, hm, ⟨g, h⟩ => (s101 hp hv hn h).bind fun st' h' ↦ by
    rcases h' with h' | h' | h'
    · exact r101 hp hv hn m (i + 1) st' (by omega) h'
    · exact .done _ (.inl h')
    · exact .done _ (.inr ⟨_, _, _, h'⟩)

theorem r70 (hp : Placed code k) (hv : Ok' x v) (hn : v.n < 2 ^ 60) : ∀ m i st, v.n - i ≤ m → AtC x k v c70 (F70 v i) st → Eventually (step1 Host.exe) (Copied x k v) st
  | 0, i, st, hm, ⟨g, h⟩ => by have := h.p.lt; omega
  | m + 1, i, st, hm, ⟨g, h⟩ => (s70 hp hv hn h).bind fun st' h' ↦ by
    rcases h' with h' | h' | h'
    · exact r70 hp hv hn m (i + 4) st' (by omega) h'
    · exact r101 hp hv hn _ _ st' rfl h'
    · exact .done _ (.inl h')

theorem r43 (hp : Placed code k) (hv : Ok' x v) (hn : v.n < 2 ^ 60) : ∀ m i st, v.n - i ≤ m → AtC x k v c43 (F43 v i) st → Eventually (step1 Host.exe) (Copied x k v) st
  | 0, i, st, hm, ⟨g, h⟩ => by have := h.p.lt; omega
  | m + 1, i, st, hm, ⟨g, h⟩ => (s43 hp hv hn h).bind fun st' h' ↦ by
    rcases h' with h' | h' | h' | h'
    · exact r43 hp hv hn m (i + 16) st' (by omega) h'
    · exact r70 hp hv hn _ _ st' (Nat.le_refl _) h'
    · exact r101 hp hv hn _ _ st' rfl h'
    · exact .done _ (.inl h')

/-- The second number of a pair finds its place. -/
theorem r246 (hp : Placed code k) (hv : Ok' x v) {s u : Nat} : ∀ h F st, AtC x k v c246 (FIns v 1 s h u F) st →
    Eventually (step1 Host.exe) (fun st' ↦ ∃ h F, AtC x k v c203 (FPut v 1 s h u F) st') st
  | 0, _, _, ⟨_, H⟩ => absurd H.p.h0 (by decide)
  | h + 1, _, _, ⟨_, H⟩ => (s246 hp hv H).bind fun st' h' ↦ by
    rcases h' with h' | ⟨-, g', h'⟩
    · exact .done _ ⟨_, _, h'⟩
    · exact (s251 hp hv h').bind fun st2 h2 ↦ h2.elim (r246 hp hv h _ st2) fun h2 ↦ .done _ ⟨_, _, h2⟩

/-- The first number of a pair finds its place. -/
theorem r224 (hp : Placed code k) (hv : Ok' x v) {s u : Nat} : ∀ h F st, h ≤ s → AtC x k v c224 (FIns v 0 s h u F) st →
    Eventually (step1 Host.exe) (fun st' ↦ ∃ h F, AtC x k v c237 (F237 v s h u F) st') st
  | 0, _, _, _, ⟨_, H⟩ => absurd H.p.h0 (by decide)
  | h + 1, _, _, hs, ⟨_, H⟩ => (s224 hp hv H).bind fun st' h' ↦ by
    rcases h' with h' | ⟨-, g', h'⟩
    · exact .done _ ⟨_, _, h'⟩
    · exact (s229 hp hv h' (by omega)).bind fun st2 h2 ↦ h2.elim (r224 hp hv h _ st2 (by omega)) fun h2 ↦ .done _ ⟨_, _, h2⟩

/-- The numbers are sorted. -/
abbrev Sorted (x : Fx) (k : Nat) (v : Cx) (st : MachineState) : Prop := ∃ F, AtC x k v c139 (F139 v 1 F) st

theorem r210 (hp : Placed code k) (hv : Ok' x v) : ∀ m s F st, v.n - s ≤ m → AtC x k v c210 (F210 v s F) st → Eventually (step1 Host.exe) (Sorted x k v) st
  | 0, s, F, st, hm, ⟨g, h⟩ => by have := h.p.lt; omega
  | m + 1, s, F, st, hm, ⟨g, h⟩ => by
    have hlt := h.p.lt
    have last : ∀ {h u F} st', AtC x k v c203 (FPut v 1 s h u F) st' → Eventually (step1 Host.exe) (Sorted x k v) st' := fun {h u F} st' ⟨g', h'⟩ ↦
      (s203 hp hv h').bind fun st2 h2 ↦ h2.elim (r210 hp hv m (s + 2) _ st2 (by omega)) fun h2 ↦ .done _ ⟨_, h2⟩
    have second : ∀ {h u F} st', AtC x k v c246 (FIns v 1 s h u F) st' → Eventually (step1 Host.exe) (Sorted x k v) st' := fun {h u F} st' h' ↦
      (r246 hp hv h F st' h').bind fun st2 ⟨_, _, h2⟩ ↦ last st2 h2
    refine (s210 hp hv h).bind fun st' h' ↦ ?_
    rcases h' with h' | h' | h' | ⟨-, h'⟩
    · refine (r224 hp hv s F st' (Nat.le_refl _) h').bind fun st2 ⟨_, _, g2, h2⟩ ↦ (s237 hp hv h2).bind fun st3 h3 ↦ ?_
      rcases h3 with h3 | h3 | h3
      · exact second st3 h3
      · exact r210 hp hv m (s + 2) _ st3 (by omega) h3
      · exact .done _ ⟨_, h3⟩
    · exact second st' h'
    · exact r210 hp hv m (s + 2) _ st' (by omega) h'
    · exact .done _ ⟨_, h'⟩

/-- All is done. -/
abbrev Done (x : Fx) (k : Nat) (v : Cx) (st : MachineState) : Prop := ∃ w F G, AtC x k v c110 (F110 v w F G) st

theorem r177 (hp : Placed code k) (hv : Ok' x v) (hn : v.n < 2 ^ 60) : ∀ m w a F G st, v.n - a ≤ m → AtC x k v c177 (F177 v w a F G) st → Eventually (step1 Host.exe) (Done x k v) st
  | 0, w, a, F, G, st, hm, ⟨g, h⟩ => by have := h.p.lt; omega
  | m + 1, w, a, F, G, st, hm, ⟨g, h⟩ => by
    have hlt := h.p.lt
    have last : ∀ {w G} st', AtC x k v c192 (F186 v 1 w a F G) st' → Eventually (step1 Host.exe) (Done x k v) st' := fun {w G} st' ⟨g', h'⟩ ↦
      (s192 hp hv hn h').bind fun st2 h2 ↦ h2.elim (fun h2 ↦ .done _ ⟨_, _, _, h2⟩) (r177 hp hv hn m _ (a + 2) F _ st2 (by omega))
    refine (s177 hp hv hn h).bind fun st' h' ↦ ?_
    rcases h' with ⟨g', h'⟩ | h' | h' | h'
    · refine (s186 hp hv h').bind fun st2 ⟨g2, h2⟩ ↦ (s189 hp hv hn h2).bind fun st3 h3 ↦ ?_
      rcases h3 with h3 | h3 | h3
      · exact .done _ ⟨_, _, _, h3⟩
      · exact r177 hp hv hn m _ (a + 2) F _ st3 (by omega) h3
      · exact last st3 h3
    · exact .done _ ⟨_, _, _, h'⟩
    · exact r177 hp hv hn m _ (a + 2) F _ st' (by omega) h'
    · exact last st' h'

theorem r139 (hp : Placed code k) (hv : Ok' x v) (hn : v.n < 2 ^ 60) : ∀ m i F st, v.n - i ≤ m → AtC x k v c139 (F139 v i F) st → Eventually (step1 Host.exe) (Done x k v) st
  | 0, i, F, st, hm, ⟨g, h⟩ => by have := h.p.lt; omega
  | m + 1, i, F, st, hm, ⟨g, h⟩ => by
    have hlt := h.p.lt
    refine (s139 hp hv hn h).bind fun st' h' ↦ ?_
    rcases h' with h' | h' | ⟨g', h'⟩ | ⟨w, h'⟩
    · exact r139 hp hv hn m (i + 1) F st' (by omega) h'
    · exact r177 hp hv hn _ _ _ _ _ st' (Nat.le_refl _) h'
    · refine (s158 hp hv hn h').bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨_, _, h2⟩ | ⟨_, _, h2⟩
      · exact r177 hp hv hn _ _ _ _ _ st2 (Nat.le_refl _) h2
      · exact .done _ ⟨_, _, _, h2⟩
    · exact .done _ ⟨_, _, _, h'⟩

end

end

end ProverX64V3Clmul.Whir.Open.Groups
