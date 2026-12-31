module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Rec

/-!
# `quicksort`: the loop

`loop_run`: by induction on `cur`'s length, a turn goes to the small sort or the return, or back to the
head on fewer entries: the first partition's left part misses the pivot, the equal one's right part too.
`qs_long`: above `32` entries, from the entry. Both reach whatever the small sort (`hss`) and the return
(`hx`) do. The callees below the frame: `median3_rec` and `quicksort` for the limit less one, when the
limit is not `0`; eager `drift::sort`, at the limit `0`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverX64V3Clmul.Isa.FieldKClosure04
open Kit (Base Hv RegsOk BornApart InVS)

set_option Elab.async false

@[expose] public section

/-- **The entry state**, with the ancestor's bytes the function's to read. -/
theorem base_ex [Kraken.Labels] {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List Ent} {m0 : MachineData}
    (h : QsPre rt S σ L xs m0) : ∃ rm, Base rt S σ xs rm m0 ∧
      (reg m0 .r9 = 0 ∨ reg m0 .r9 ≠ 0 ∧ (reg m0 .r9, 32) ∈ rm) := by
  obtain ⟨hrt, hdf, hv, hn, -, hms, -, -, hr, hend⟩ := h
  rcases hr with ⟨h0, hr⟩ | ⟨h0, hma, hr⟩
  · exact ⟨[], ⟨hrt, hv, hn, hms, fun x hx => (List.not_mem_nil hx).elim, hr, hdf, hend⟩, .inl h0⟩
  · refine ⟨[(reg m0 .r9, 32)], ⟨hrt, hv, hn, hms, fun x hx => ?_, hr, hdf, hend⟩,
      .inr ⟨h0, List.mem_singleton_self _⟩⟩
    rw [List.mem_singleton] at hx
    subst hx
    exact hma

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List Ent}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat} {D : MachineState → Prop}

/-- What the loop calls: `median3_rec`, on runs of `cur`'s length over `8`, so fewer than `8^4`
entries, and the recursion when the limit is not `0`, eager `drift::sort`,
`memcpy`; each fits below the frame. -/
structure Callees (rt : Runtime) (S L : Nat) : Prop where
  frame : F ≤ S
  cpy : MemcpySpec rt (S - F)
  eager : ∃ Sd, Sd + F ≤ S ∧ DriftSpec rt Sd true
  med : 0 < L → ∃ Sm, Sm + F ≤ S ∧ ∀ σ (ys : List Ent) v, Spec (Kraken.label! med3Label)
    (fun m => Median3Pre rt Sm σ EntAt 32 ys v m ∧ (reg m .rcx).toNat < 8 ^ 4)
    (fun m m' => Median3Post rt Sm σ 32 ys.length v m m' ∧ HoleKept m m' ∧ Kept m.dmem m'.dmem)
  rec_ : 0 < L → ∃ Sr, Sr + F ≤ S ∧ QsSpec rt Sr (L - 1)

/-- **The loop**, on `cur` of any length. -/
theorem loop_run (hp : Placed code k) (hcl : Callees rt S L) (hb : Base rt S σ xs rm m0) (h14 : xs.length ≤ 2 ^ 14)
    (hK : xs.length ≤ Kn m0)
    (hss : ∀ st, AtQ rt σ S m0 k ss (PSs m0 xs) st → Eventually (step1 Host.exe) D st)
    (hx : ∀ st, AtQ rt σ S m0 k x (fun _ d => ∃ ys, ys.Perm xs ∧ ElemsAt EntAt 32 d.dmem (reg m0 .rdi) ys) st →
      Eventually (step1 Host.exe) D st) :
    ∀ n A cur B st, cur.length ≤ n → AtQ rt σ S m0 k lp (PLp m0 xs rm L A cur B) st →
      Eventually (step1 Host.exe) D st := by
  have hS := hcl.frame
  intro n
  induction n with
  | zero =>
    intro A cur B st hn ⟨g, h⟩
    obtain ⟨-, -, -, -, -, hlc, -⟩ := h.p
    have := hlc.big
    omega
  | succ n ih =>
    intro A cur B st hn h
    -- the equal partition
    have heq : ∀ cur' s, 0 < L → cur'.length = cur.length → AtQ rt σ S m0 k e0 (PP0 m0 xs rm (L - 1) A cur' B) s →
        Eventually (step1 Host.exe) D s := fun cur' s hL hc h => by
      refine Eventually.bind (scan2 hp hS hb hK h14 hcl.cpy h) fun _ h => ?_
      refine Eventually.bind (copy2 hp hS hb hK h14 h) fun _ h => h.elim (fun h => ?_) (hx _)
      refine Eventually.bind (rd2_step hp hS hb h) fun _ h => h.elim (fun ⟨A', cur2, h1, h⟩ => ?_) (hss _)
      exact ih A' cur2 B _ (by omega) (atq_mono h fun _ _ h => h.mono (Nat.sub_le _ _))
    -- the first partition
    have hfst : ∀ s, 0 < L → AtQ rt σ S m0 k p0 (PP0 m0 xs rm (L - 1) A cur B) s →
        Eventually (step1 Host.exe) D s := fun s hL h => by
      obtain ⟨Sr, hSr, hqs⟩ := hcl.rec_ hL
      refine Eventually.bind (scan1 hp hS hb hK h14 hcl.cpy h) fun _ h => ?_
      refine Eventually.bind (copy1 hp hS hb hK h14 h) fun _ h => ?_
      refine Eventually.bind (rd1_step hp hS hb h14 hK hqs hSr h) fun _ h => ?_
      rcases h with ⟨cur', hc, h⟩ | ⟨X, hX, h⟩
      · exact heq cur' _ hL hc h
      refine Eventually.bind (rq_step hp hS hb h) fun _ h => h.elim (fun ⟨B', h⟩ => ?_) (hss _)
      exact ih A X B' _ (by omega) (atq_mono h fun _ _ h => h.mono (Nat.sub_le _ _))
    -- the pivot
    have hpk : ∀ s, AtQ rt σ S m0 k pk (PPk m0 xs rm L A cur B) s → Eventually (step1 Host.exe) D s :=
      fun s ⟨_, h⟩ => by
        refine Eventually.bind (pk_step hp hS hb h14 h) fun _ ⟨hL, h⟩ => h.elim (hfst _ hL) fun ⟨_, h⟩ => ?_
        exact Eventually.bind (an_step hp hS hb h) fun _ h => h.elim (hfst _ hL) (heq cur _ hL rfl)
    obtain ⟨g, h⟩ := h
    have hmed : ∃ Sm, (∀ σ (ys : List Ent) v, 0 < L → Spec (Kraken.label! med3Label)
        (fun m => Median3Pre rt Sm σ EntAt 32 ys v m ∧ (reg m .rcx).toNat < 8 ^ 4)
    (fun m m' => Median3Post rt Sm σ 32 ys.length v m m' ∧ HoleKept m m' ∧ Kept m.dmem m'.dmem)) ∧
        (0 < L → Sm + F ≤ S) := by
      by_cases hL : 0 < L
      · obtain ⟨Sm, h1, h2⟩ := hcl.med hL
        exact ⟨Sm, fun σ ys v _ => h2 σ ys v, fun _ => h1⟩
      · exact ⟨0, fun _ _ _ h => absurd h hL, fun h => absurd h hL⟩
    obtain ⟨Sm, hm1, hm2⟩ := hmed
    refine Eventually.bind (lp_step hp hS hb h14 hm1 hm2 h) fun _ h => ?_
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨Sd, hSd, hdr⟩ := hcl.eager
      exact Eventually.bind (dr_step hp hS hb h14 hK hdr hSd h) fun _ h => hx _ h
    · exact Eventually.bind (md_step hp hS hb h) fun _ h => hpk _ h
    · exact Eventually.bind (m3_step hp hS hb h) fun _ h => hpk _ h

/-- **Above `32` entries**, from the entry. -/
theorem qs_long (hp : Placed code k) (hcl : Callees rt S L) (hpre : QsPre rt S σ L xs m0) (h33 : 33 ≤ xs.length)
    (hb : Base rt S σ xs rm m0) (hanc : reg m0 .r9 = 0 ∨ reg m0 .r9 ≠ 0 ∧ (reg m0 .r9, 32) ∈ rm)
    (hss : ∀ st, AtQ rt σ S m0 k ss (PSs m0 xs) st → Eventually (step1 Host.exe) D st)
    (hx : ∀ st, AtQ rt σ S m0 k x (fun _ d => ∃ ys, ys.Perm xs ∧ ElemsAt EntAt 32 d.dmem (reg m0 .rdi) ys) st →
      Eventually (step1 Host.exe) D st) : Eventually (step1 Host.exe) D ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨-, -, hv, hn, h14, -, hK, hL, -, -⟩ := hpre
  exact Eventually.bind (ep_step hp hcl.frame hb hv hn h33 hL hanc) fun _ h =>
    loop_run hp hcl hb h14 hK hss hx xs.length [] xs [] _ le_rfl h

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
