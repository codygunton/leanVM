module

public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2

/-!
# A faster form of `callOk2` for the kernel

`callOk2` checks each word the call keeps byte by byte (`wordOk`), as `edgeOk2` does; a cut that
keeps a staged group (192 words) over a leaf that stages another costs the kernel more than a
module's memory. `callOkF k0` checks a kept word once, by `EdgeFast`'s `wordOkF`, when neither its
value nor its region's base reads a ghost the call sets (`exFree`): then `wordOk` with the call's
ghosts excluded is `wordOk` with none (`wordOk_ex`).

- `callOk2_of_callOkF`: the fast check implies `callOk2`.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- Region `r` of `B`: its base ghost not in `ex`. -/
def regFree (ex : List Nat) (B : Cut) (r : Nat) : Bool :=
  match B.rs[r]? with
  | some (v, _) => !ex.contains v
  | none => true

/-- A value reading no ghost of `ex`, its pointers' regions' bases included. -/
def exFree (ex : List Nat) (B : Cut) : Sym → Bool
  | .var j => !ex.contains j
  | .ptr r _ => regFree ex B r
  | .bin _ _ a b => exFree ex B a && exFree ex B b
  | .un _ _ a => exFree ex B a
  | _ => true

/-- A word after a call: `cwordOk2` with a kept word by `wordOkF`. -/
def cwordOkF (k0 : Nat) (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut) (S : SState) (clim cp : List (Nat × Nat × Nat)) (p : Nat) (w : Write) : Bool :=
  (decide (w.r < p) && decide (w.off + w.n ≤ sizeAt B w.r) && regFree (exOf res resM) B w.r &&
    exFree (exOf res resM) B w.v && wordOkF k0 σ A B S w &&
    match rmap σ (exOf res resM) A B w.r with
    | some r' => avoid A r' w.off (w.off + w.n) clim
    | none => false) ||
  (decide (p ≤ w.r) && copyWord σ (exOf res resM) A B S cp w) || resWord σ (exOf res resM) res resM A B p w

/-- `callOk2` with the words by `cwordOkF`, `σ`'s ghosts all from `k0 ≥ 18`. -/
def callOkF (k0 : Nat) (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2) (p : Nat) (S : SState) (lim clim : List (Nat × Nat × Nat))
    (cp : List (Nat × Nat × Nat)) : Bool :=
  let ex := exOf res resM
  (Nat.ble 18 k0 && σ.all (fun q => Nat.ble k0 q.1)) && ex.all (fun j => decide (18 ≤ j)) &&
    B.regs.all (cregOk2 σ res ex A.toCut B.toCut S) && B.vregs.isEmpty &&
    B.words.all (cwordOkF k0 σ res resM A.toCut B.toCut S clim cp p) &&
    inherits σ ex A.toCut B.toCut p && roOk σ ex A.toCut B.toCut p && writesWithin S lim &&
    bornOk σ ex A B p && labelsOk σ ex A B && newDirty B p && newRw B p

end

public section

variable {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut}

theorem rmap_ex {r : Nat} (h : regFree ex B r = true) : rmap σ ex A B r = rmap σ [] A B r := by
  unfold regFree at h
  unfold rmap
  split
  · rename_i v n hv
    rw [hv] at h
    simp only [Bool.not_eq_true'] at h
    rw [h]
    rfl
  · rfl

theorem baseSub_ex {r : Nat} (h : regFree ex B r = true) : baseSub σ ex B r = baseSub σ [] B r := by
  unfold regFree at h
  unfold baseSub
  split
  · rename_i v n hv
    rw [hv] at h
    simp only [Bool.not_eq_true'] at h
    rw [h]
    rfl
  · rfl

theorem tsub_ex : ∀ e, exFree ex B e = true → tsub σ ex A B e = tsub σ [] A B e
  | .var j, h => by
    simp only [exFree, Bool.not_eq_true'] at h
    simp only [tsub, h, List.contains_nil]
    rfl
  | .ptr r o, h => by
    simp only [exFree] at h
    simp only [tsub, rmap_ex h, baseSub_ex h]
  | .bin op w a b, h => by
    simp only [exFree, Bool.and_eq_true] at h
    simp only [tsub, tsub_ex a h.1, tsub_ex b h.2]
  | .un op w a, h => by
    simp only [exFree] at h
    simp only [tsub, tsub_ex a h]
  | .lit _, _ | .label _, _ | .reg _, _ | .load _ _ _, _ | .loadx _ _ _ _, _ | .retAddr, _ | .vreg _ _, _
  | .tern _ _ _ _ _, _ | .ite _ _ _, _ => rfl

theorem wordOk_ex {S : SState} {w : Write} (hr : regFree ex B w.r = true) (hv : exFree ex B w.v = true) :
    wordOk σ ex A B S w = wordOk σ [] A B S w := by
  unfold wordOk
  rw [rmap_ex hr, tsub_ex _ hv]

theorem cwordOk2_of_cwordOkF {k0 : Nat} (hk : σ.all (fun q => Nat.ble k0 q.1) = true)
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {S : SState} {clim cp : List (Nat × Nat × Nat)}
    {p : Nat} {w : Write} (h : cwordOkF k0 σ res resM A B S clim cp p w = true) :
    cwordOk2 σ res resM A B S clim cp p w = true := by
  unfold cwordOkF at h
  unfold cwordOk2
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with (⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ | h) | h
  · exact .inl (.inl ⟨⟨⟨h1, h2⟩, by rw [wordOk_ex h3 h4]; exact wordOk_of_wordOkF hk h5⟩, h6⟩)
  · exact .inl (.inr h)
  · exact .inr h

/-- **The fast check implies `callOk2`.** -/
theorem callOk2_of_callOkF {k0 : Nat} {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut2} {p : Nat} {S : SState} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOkF k0 σ res resM A B p S lim clim cp = true) : callOk2 σ res resM A B p S lim clim cp = true := by
  unfold callOkF at h
  unfold callOk2
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h18, hk⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨List.all_eq_true.mpr fun q hq => ?_, h1⟩, h2⟩, h3⟩,
    List.all_eq_true.mpr fun w hw => cwordOk2_of_cwordOkF hk (List.all_eq_true.mp h4 w hw)⟩, h5⟩, h6⟩, h7⟩,
    h8⟩, h9⟩, h10⟩, h11⟩
  have := List.all_eq_true.mp hk q hq
  simp only [Nat.ble_eq] at h18 this
  simpa using (by omega : 18 ≤ q.1)

end

end ProverAsm.Bus.X64.VFold
