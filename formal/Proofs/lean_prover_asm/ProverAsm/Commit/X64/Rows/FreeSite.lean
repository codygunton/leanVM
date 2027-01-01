module

public import ProverAsm.Commit.X64.Rows.DispDone
public import ProverAsm.Commit.X64.Rows.RebFree
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, tag 2: the frees after `Rebuild::run`, and the record of the runtime

- `AtSite.freePre`: what the frees of the blocks `bl` need, at a site that has them;
- `AtSite.freed`: the site after the frees, with the blocks that are left.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- The state `σ`, and the blocks `bl` its memory. -/
def own2 (σ : RtState) (bl : List (BitVec 64 × Nat)) : RtState := { σ with own := fun q => σ.own q ∨ InRegions bl q }

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S N start n : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {m0 : MachineData}
  {L bl : List (BitVec 64 × Nat)} {ls : Nat → BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)}
  {W : BitVec 64 → Prop} {d : DataMem}

theorem AtSite.freePre (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    (hW : ArmPre rt S σ0 N n ps msg (reg m0 .rcx) m0) (hsub : ∀ b ∈ bl, b ∈ L) (hn : bl.Nodup) :
    FreePre rt S (own2 σ bl) σ { m0 with dmem := d } ps msg.length bl := by
  have hown : ∀ q, (own2 σ bl).own q → σ.own q ∨ InRegions L q := fun q hq =>
    hq.imp id fun ⟨b, hb, hx⟩ => ⟨b, hsub b hb, hx⟩
  exact
    { ctx := h.ctxLater hown
      al := hW.al
      ground := h.ground hW hown
      resGot := (hW.apart (reg m0 .rdi, 24) List.mem_cons_self).2.2
      rt := ⟨h.since.disp.1, fun a ha => .inl (.inl ha), fun _ _ hn => hn, rfl, rfl⟩
      live := fun b hb => h.live b (hsub b hb)
      own := fun b hb i hi => .inr ⟨b, hb, inRange_lt hi⟩
      nodup := hn }

/-- **The stretch of the frees**, from what the walk says at its end. -/
theorem AtSite.freed (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    (hW : ArmPre rt S σ0 N n ps msg (reg m0 .rcx) m0) (hsub : ∀ b ∈ bl, b ∈ L) (hn : bl.Nodup)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k { m0 with dmem := d } 608 (Out 608 [] (own2 σ bl) S { m0 with dmem := d })
      (Hp (own2 σ bl) { m0 with dmem := d }) c P g st (rtRel (own2 σ bl).own)) {M : Nat}
    (hstd : StdCut 608 M [1] [] (own2 σ bl) S { m0 with dmem := d } c g) (hx : ExOk 608 [1] c [] = true)
    (h1 : (c.regions g)[1]? = some (reg m0 .rdi, 24)) {σ' : RtState}
    (hrt : RtOk rt (own2 σ bl) { m0 with dmem := d } σ' st.data)
    (hl : ∀ b, b ∈ σ'.live ↔ b ∉ bl ∧ b ∈ σ.live) : Stretch rt S m0 bl [] σ σ' d st.data.dmem := by
  have hF := h.freePre hW hsub hn
  have hfr := exit_frame (R := InRange (reg m0 .rdi) 24) hF.ctx hA hstd (fun r hr b z hb j hj => by
      obtain rfl := List.mem_singleton.mp hr
      rw [h1] at hb
      cases hb
      exact inRange_lt hj) (lim := []) hx (st' := st) (by rw [List.append_nil]; exact hA.frame)
  exact
    { rt := hrt.1
      thr := hrt.threads
      own := fun q hq => by
        rcases hrt.2 q hq with (h | h) | h
        · exact .inl h
        · exact .inr (.inr h)
        · exact .inr (.inl h)
      same := hfr.mono fun q hq => by
        rcases hq with (hq | hq) | hq | hq | hq | hq
        · exact .inl hq
        · exact .inr (.inr (.inl (.inr hq)))
        · exact .inr (.inl hq)
        · exact .inr (.inr (.inl (.inl hq)))
        · exact absurd hq not_inRegions_nil
        · exact .inr (.inr (.inr hq))
      kept := fun q hq hm => hA.kept.off q hq hm
      still := fun b hb hn => (hl b).mpr ⟨hn, hb⟩
      gone := fun b hb hb' => ((hl b).mp hb').1 hb
      fresh := fun b hb hn => absurd ((hl b).mp hb).2 hn }

omit [Host] in
/-- A member of a list after erasures of the blocks `bl`. -/
theorem mem_eraseAll {b : BitVec 64 × Nat} : ∀ (fr : List (BitVec 64 × Nat)) {l : List (BitVec 64 × Nat)}, l.Nodup →
    (b ∈ fr.foldl List.erase l ↔ b ∉ fr ∧ b ∈ l)
  | [], l, _ => by simp
  | x :: fr, l, hl => by
    show b ∈ fr.foldl List.erase (l.erase x) ↔ _
    rw [mem_eraseAll fr (hl.erase x), hl.mem_erase_iff, List.mem_cons, not_or]
    tauto

omit [Host] in
/-- The runtime's live blocks are pairwise different. -/
theorem live_nodup [Kraken.Labels] {d : DataMem} (h : LiveApart σ d) : σ.live.Nodup := by
  refine List.Pairwise.imp_of_mem ?_ h.2.1
  rintro a b ha hb hab rfl
  have := (h.2.2 a ha).2.2.2.2.1
  unfold Apart at hab
  omega

/-- Two different blocks of the site share no byte. -/
theorem AtSite.sep (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    {b : BitVec 64 × Nat} (hb : b ∈ L) (hsub : ∀ x ∈ bl, x ∈ L) (hn : b ∉ bl) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬InRegions bl q := fun ⟨x, hx, hq'⟩ =>
  live_not_both h.since.disp.1.2.1 (h.live b hb) (h.live x (hsub x hx)) (fun he => hn (by rw [he]; exact hx)) hq hq'

/-- **A block that is not freed** is the walk's to read, apart from the result. -/
theorem AtSite.blockMine (h : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 L σ ls bs W d)
    (hW : ArmPre rt S σ0 N n ps msg (reg m0 .rcx) m0) {b : BitVec 64 × Nat} (hb : b ∈ L) (hsub : ∀ x ∈ bl, x ∈ L)
    (hn : b ∉ bl) : NoWrap b.1 b.2 ∧ (∀ i < b.2, Mine [] (own2 σ bl) S { m0 with dmem := d } (b.1 + BitVec.ofNat 64 i)) ∧
      Apart b.1 b.2 (reg m0 .rdi) 24 := by
  have hbl := h.since.disp.1.2.1.2.2 b (h.live b hb)
  refine ⟨hbl.2.1, fun i hi => ?_, ?_⟩
  · have hq : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := inRange_lt hi
    obtain ⟨-, h2, h3, -, h5, -⟩ := h.block hb hq
    exact ⟨h2, fun ho => ho.elim h3 (h.sep hb hsub hn hq), h5, not_inRegions_nil⟩
  · have hg := h.ground (σv := own2 σ L) hW (fun _ hq => hq) (reg m0 .rdi, 24)
      (List.mem_append_left _ List.mem_cons_self)
    exact apart_of_sep (Q := InRegions L) hbl.2.2.2.2.1 (by decide) (fun i hi => ⟨b, hb, inRange_lt hi⟩)
      fun i hi hx => (hg.2 i hi).2.1 (.inr hx)

end

#guard_axioms AtSite.freed
#guard_axioms AtSite.blockMine

end

end ProverAsm.Commit.X64.Rows
