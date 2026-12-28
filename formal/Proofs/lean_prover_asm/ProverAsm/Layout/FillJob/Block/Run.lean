module

public import ProverAsm.Layout.FillJob.Block.SiteSteps
public import ProverAsm.Layout.FillJob.Block.RowEnd

/-!
# The fills' block closures: from a row's sites to the block

A block closure's row has no loop: its walks compose (`Eventually.bindR`), and the one loop, over the rows, is an
induction on the rows left.

- `site_run`: from a site's start (`SiteIn`), through its cuts, to what its value's cuts reach;
- `sites_run`: from site 1's start to the last site's;
- `row_sites`: a row's sites, from site 1's start to the end or the next row's head;
- `rows_run`: from a row's head to the block's end, given a run from each row's head to the end or the next row's.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

section
variable [Host] {sh : Shape} {K : Sites} {k : Nat} {B : Blk} {g : Nat → BitVec 64} {st : MachineState}

/-- At cut `c` of a block. -/
abbrev AtC (sh : Shape) (B : Blk) (k : Nat) (c : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop := At2 k B.m0 8 (B.Out sh) (fun _ _ => False) c P g st

/-- **From a site's start**, through its cuts: `gpow[x]`'s load, or past the `Once` word (`c_step`) `TABLES[0][x]`'s
load or past `clmul`'s call; each with the site's value reaches `Q`, which holds at a stop. -/
theorem site_run {Bg Bc Bl Br : Cut2} {s : Nat} {Q : MachineState → Prop} (hQ : ∀ st, AtStop st → Q st)
    (hG : ∀ g' st, AtC sh B k Bg (AtSite sh K B s 0) g' st → g' 26 = g 26 → Eventually (B.tr sh) Q st)
    (hC : ∀ g' st, AtC sh B k Bc (AtSite sh K B s 1) g' st → Eventually (B.tr sh) (fun st' => AtStop st' ∨ ∃ g'',
      (AtC sh B k Bl (AtSite sh K B s 4) g'' st' ∨ AtC sh B k Br (AtSite sh K B s 3) g'' st') ∧ g'' 26 = g' 26) st)
    (hL : ∀ g' st, AtC sh B k Bl (AtSite sh K B s 4) g' st → g' 26 = g 26 → Eventually (B.tr sh) Q st)
    (hR : ∀ g' st, AtC sh B k Br (AtSite sh K B s 3) g' st → g' 26 = g 26 → Eventually (B.tr sh) Q st)
    (h : AtStop st ∨ SiteIn sh K B k s Bg Bc g st) : Eventually (B.tr sh) Q st := by
  rcases h with h | ⟨g', h | h, h26⟩
  · exact .done _ (hQ _ h)
  · exact hG g' st h h26
  · refine (hC g' st h).bindR fun st' h' => ?_
    rcases h' with h' | ⟨g'', h' | h', h26'⟩
    · exact .done _ (hQ _ h')
    · exact hL g'' st' h' (h26'.trans h26)
    · exact hR g'' st' h' (h26'.trans h26)

/-- A site's start at a row is one at the same row under other ghosts. -/
theorem SiteIn.rebase {Bg Bc : Cut2} {s : Nat} {g' : Nat → BitVec 64} (h26 : g' 26 = g 26)
    (h : SiteIn sh K B k s Bg Bc g' st) : SiteIn sh K B k s Bg Bc g st :=
  let ⟨g'', h', h26'⟩ := h
  ⟨g'', h', h26'.trans h26⟩

/-- **From site 1's start to site `n`'s**, given each site's run to the next's. -/
theorem sites_run {gC cC : Nat → Cut2} {n : Nat}
    (hs : ∀ s, 1 ≤ s → s < n → ∀ st, (AtStop st ∨ SiteIn sh K B k s (gC s) (cC s) g st) →
      Eventually (B.tr sh) (fun st' => AtStop st' ∨ SiteIn sh K B k (s + 1) (gC (s + 1)) (cC (s + 1)) g st') st) :
    ∀ s, 1 ≤ s → s ≤ n → ∀ st, (AtStop st ∨ SiteIn sh K B k 1 (gC 1) (cC 1) g st) →
      Eventually (B.tr sh) (fun st' => AtStop st' ∨ SiteIn sh K B k s (gC s) (cC s) g st') st := by
  intro s h1 hn
  induction s, h1 using Nat.le_induction with
  | base => exact fun st h => .done _ h
  | succ s h1 ih => exact fun st h => (ih (by omega) st h).bindR (hs s h1 (by omega))

/-- At site `s`'s value: `gpow[x]`'s load, past `clmul`'s call, or `TABLES[0][x]`'s load. -/
abbrev AtVal (sh : Shape) (K : Sites) (B : Blk) (k : Nat) (gC rC loC : Nat → Cut2) (s : Nat) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  AtC sh B k (gC s) (AtSite sh K B s 0) g st ∨ AtC sh B k (rC s) (AtSite sh K B s 3) g st ∨
    AtC sh B k (loC s) (AtSite sh K B s 4) g st

/-- The block's end, a stop, or the next row's head, from a row of `g`. -/
abbrev RowNext (sh : Shape) (B : Blk) (k tl : Nat) (Bl : Cut2) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  Done sh B k tl st' ∨ ∃ g', AtC sh B k Bl (AtLoop sh B) g' st' ∧ (g' 26).toNat = (g 26).toNat + 1

/-- What follows a row is the same from the row's other ghosts. -/
theorem RowNext.rebase {tl : Nat} {Bl : Cut2} {g' : Nat → BitVec 64} (h : RowNext sh B k tl Bl g' st)
    (h26 : g' 26 = g 26) : RowNext sh B k tl Bl g st :=
  h.imp_right fun ⟨g'', h', e⟩ => ⟨g'', h', by rw [e, h26]⟩

/-- **A row's `n` sites**, from site 1's start: given each site's run past its `Once` word (`hC`), from its value to the
next site's start (`hN`), and from site `n`'s value to the end or the next row's head (`hL`). -/
theorem row_sites {gC cC loC rC : Nat → Cut2} {n tl : Nat} {Bl : Cut2} (hn : 1 ≤ n)
    (hC : ∀ s, 1 ≤ s → s ≤ n → ∀ g st, AtC sh B k (cC s) (AtSite sh K B s 1) g st →
      Eventually (B.tr sh) (fun st' => AtStop st' ∨ ∃ g', (AtC sh B k (loC s) (AtSite sh K B s 4) g' st' ∨
        AtC sh B k (rC s) (AtSite sh K B s 3) g' st') ∧ g' 26 = g 26) st)
    (hN : ∀ s, 1 ≤ s → s < n → ∀ g st, AtVal sh K B k gC rC loC s g st → Eventually (B.tr sh)
      (fun st' => AtStop st' ∨ SiteIn sh K B k (s + 1) (gC (s + 1)) (cC (s + 1)) g st') st)
    (hL : ∀ g st, AtVal sh K B k gC rC loC n g st → Eventually (B.tr sh) (RowNext sh B k tl Bl g) st)
    (h : AtStop st ∨ SiteIn sh K B k 1 (gC 1) (cC 1) g st) : Eventually (B.tr sh) (RowNext sh B k tl Bl g) st := by
  refine (sites_run (gC := gC) (cC := cC) (n := n) (fun s h1 hs st h => ?_) n hn le_rfl st h).bindR fun st4 h4 => ?_
  · have next : ∀ {g' st}, AtVal sh K B k gC rC loC s g' st → g' 26 = g 26 → Eventually (B.tr sh)
        (fun st' => AtStop st' ∨ SiteIn sh K B k (s + 1) (gC (s + 1)) (cC (s + 1)) g st') st :=
      fun h h26 => (hN s h1 hs _ _ h).monoR fun _ h => h.imp_right (SiteIn.rebase h26)
    exact site_run (fun _ h => .inl h) (fun _ _ h => next (.inl h)) (hC s h1 (by omega))
      (fun _ _ h => next (.inr (.inr h))) (fun _ _ h => next (.inr (.inl h))) h
  · have last : ∀ {g' st}, AtVal sh K B k gC rC loC n g' st → g' 26 = g 26 →
        Eventually (B.tr sh) (RowNext sh B k tl Bl g) st := fun h h26 => (hL _ _ h).monoR fun _ h => h.rebase h26
    exact site_run (fun _ h => .inl (.inr h)) (fun _ _ h => last (.inl h)) (hC n hn le_rfl)
      (fun _ _ h => last (.inr (.inr h))) (fun _ _ h => last (.inr (.inl h))) h4

/-- **From a row's head to the block's end or a stop**, given a run from each row's head to the end or the next
row's head. -/
theorem rows_run {tl : Nat} {Bl : Cut2}
    (hrow : ∀ g st, AtC sh B k Bl (AtLoop sh B) g st → Eventually (B.tr sh) (fun st' => Done sh B k tl st' ∨
      ∃ g', AtC sh B k Bl (AtLoop sh B) g' st' ∧ (g' 26).toNat = (g 26).toNat + 1) st)
    (h : AtC sh B k Bl (AtLoop sh B) g st) : Eventually (B.tr sh) (Done sh B k tl) st := by
  generalize hn : B.cnt sh - (g 26).toNat = n
  induction n generalizing g st with
  | zero =>
    obtain ⟨-, -, j, hr⟩ := h.p
    have := hr.1
    have := hr.2.1
    omega
  | succ n ih =>
    refine (hrow g st h).bindR fun st' h' => ?_
    rcases h' with h' | ⟨g', h', h26⟩
    · exact .done _ h'
    · exact ih h' (by omega)

end

end

end ProverAsm.Layout.FillJob.Block
