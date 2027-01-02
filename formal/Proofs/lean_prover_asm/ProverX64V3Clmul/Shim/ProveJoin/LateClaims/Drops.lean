module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Kit
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Walks
import ProverAsm.Heavy

/-!
# The drops after the table sumcheck

- `drop_inputs`: 5290 to 5353, the six inputs: two `Vec`s in each, and the array.
- `drop_columns`: 5353 to 5422, the columns' slices and the two `Vec`s of virtual columns, whose headers become empty; the bus's result moves from 480 to 320, and the tables' claims from 1712 to 816.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen got_seen own_live got_own own_nodup own_eq own_apart frOf inRange_lt')

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- The blocks that are there. -/
abbrev blocksOf (bs : List (Option (BitVec 64 × Nat))) : List (BitVec 64 × Nat) := bs.flatMap Option.toList

/-- **A `Vec` of `Vec`s at `o` in the frame**, with its capacity and buffer: `es` has the elements' blocks, `ob` its own. -/
structure VecVecIs [Kraken.Labels] (d : DataMem) (m0 : MachineData) (o : Nat) (cap ptr : BitVec 64) (es : List (Option (BitVec 64 × Nat))) (ob : Option (BitVec 64 × Nat)) : Prop where
  capW : WordAt d (fr m0 o) 8 cap.toNat
  buf : WordAt d (fr m0 (o + 8)) 8 ptr.toNat
  len : WordAt d (fr m0 (o + 16)) 8 es.length
  elems : ∀ i b, es[i]? = some b → VecIs d ptr (24 * i) b
  outer : cap = 0 ∧ ob = none ∨ cap ≠ 0 ∧ ∃ z, ob = some (ptr, z)
  room : es ≠ [] → ∃ z, ob = some (ptr, z) ∧ 24 * es.length ≤ z

/-- The ranges that the drops of the columns write. -/
abbrev movedL : List (Nat × Nat) := [(192, 200), (320, 440), (816, 840), (1848, 1896)]

/-- **An empty `Vec` at `o` in the frame.** -/
def EmptyAt [Kraken.Labels] (d : DataMem) (m0 : MachineData) (o : Nat) : Prop := WordAt d (fr m0 o) 8 0 ∧ WordAt d (fr m0 (o + 8)) 8 8 ∧ WordAt d (fr m0 (o + 16)) 8 0

/-- The value of a ghost's symbol. -/
abbrev val (v : Nat → BitVec 64) : Sym → BitVec 64
  | .var i => v i
  | _ => 0

/-- The address of `free`. -/
abbrev freeAt [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! "free").toBitVec

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k i n : Nat} {s0 st : MachineState} {R : MachineState → Prop} {L : List (Nat × Nat)} {d0 : DataMem} {p q : BitVec 64}

local notation "Here'" => Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 L d0

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hpl : Placed peCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S)
include H hpl hfree hSr

omit H hpl hfree hSr in
theorem allOf_append {α : Type} {P : α → Prop} : ∀ {l l' : List α}, AllOf P (l ++ l') ↔ AllOf P l ∧ AllOf P l'
  | [], _ => ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  | _ :: _, _ => ⟨fun h ↦ have := allOf_append.mp h.2; ⟨⟨h.1, this.1⟩, this.2⟩, fun h ↦ ⟨h.1.1, allOf_append.mpr ⟨h.1.2, h.2⟩⟩⟩

/-! ## The inputs -/

/-- **The drop of one `Vec` of the inputs.** -/
theorem drop_input {b : Option (BitVec 64 × Nat)} (h : Here' i (b.toList ++ own) (b.toList ++ own) σ' st) (hin : (p, 576) ∈ own) {o : Nat} (ho : o + 16 ≤ 576) (hv : VecIs d0 p o b) {rg : List (Reg64 × Sym)}
    (hw : walkOkJ jumps dropCuts (tm i n rg [⟨1, o, 8, .var 20⟩, ⟨1, o + 8, 8, .var 21⟩, ⟨2, 0, 8, .label "free"⟩] [(18, 576), (19, 8)] [1, 2] [(gotLabel "free", 2)])
      (dropped n [(.rbx, .label "free"), (.r14, .ptr 1 0)]) = true) (hrg : ∀ E : Env, E.base 1 = p → AllOf (fun r ↦ reg st.data r.1 = r.2.eval E) rg)
    (cont : ∀ st' σ'', Here' n own own σ'' st' → reg st'.data .rbx = freeAt → reg st'.data .r14 = p → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hin' : (p, 576) ∈ b.toList ++ own := List.mem_append_right _ hin
  obtain ⟨cap, ptr, w1, w2, hb⟩ := hv.keep fun j hj ↦ h.same _ hin' _ (inRange_lt' (by simp only; omega))
  obtain ⟨hs, ha⟩ := block_got H h.kept hin' free_sym (o := 0) (n := 576) (by simp) (by decide)
  simp only [BitVec.add_zero] at hs ha
  refine go H hpl h.kept hw [p, gotAddr "free", cap, ptr] 0 rfl rfl h.pc hs ha (.inl rfl) h.reach (hrg _ rfl) ⟨w1, w2, got_word h.kept free_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, rfl, trivial⟩ rfl
    ⟨fun st' G K ↦ ?_, fun st' G K ↦ ?_, trivial⟩
  · have hc : cap = 0 := (isE_iff G.conds.1).mp rfl
    obtain ⟨-, rfl⟩ := hb.resolve_right fun hx ↦ hx.1 hc
    exact cont st' σ' (h.leaf H (fun _ hb ↦ hb) G K rfl rfl) G.regs.1 (G.regs.2.1.trans (ptr0_eval _ _))
  · have hc : cap ≠ 0 := fun hx ↦ absurd ((isE_iff G.conds.1).mpr hx) (by decide)
    obtain ⟨-, z, rfl⟩ := hb.resolve_left fun hx ↦ hc hx.1
    refine Here.free H hfree hSr h (fun _ hb ↦ hb) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩) G K rfl rfl G.regs.2.2.1 fun st'' σ'' h'' hr _ ↦ ?_
    exact cont st'' σ'' h'' ((hr .rbx rfl).trans G.regs.1) ((hr .r14 rfl).trans (G.regs.2.1.trans (ptr0_eval _ _)))

/-- The drops of the `Vec`s from the number `j + 1` on. -/
theorem drop_inputs_from : ∀ (bs : List (Option (BitVec 64 × Nat))) (j : Nat) {st : MachineState} {σ' : RtState}, j + bs.length = 11 → (∀ i b, bs[i]? = some b → VecIs d0 p (inputOff (j + i + 1)) b) → (p, 576) ∈ own →
    Here' (5295 + 5 * j) (blocksOf bs ++ own) (blocksOf bs ++ own) σ' st → reg st.data .rbx = freeAt → reg st.data .r14 = p →
    (∀ st' σ'', Here' 5350 own own σ'' st' → reg st'.data .rbx = freeAt → reg st'.data .r14 = p → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st
  | [], j, st, σ', hj, _, _, h, h1, h2, cont => by
    obtain rfl : j = 11 := hj
    exact cont st σ' h h1 h2
  | b :: bs, j, st, σ', hj, hv, hin, h, h1, h2, cont => by
    rw [List.length_cons] at hj
    have e : blocksOf (b :: bs) ++ own = b.toList ++ (blocksOf bs ++ own) := by rw [blocksOf, List.flatMap_cons, List.append_assoc]
    rw [e] at h
    refine drop_input H hpl hfree hSr h (List.mem_append_right _ hin) (o := inputOff (j + 1)) (by unfold inputOff; omega) (hv 0 _ rfl) (okIn j (by omega)) (fun E hE ↦ ⟨h1, h2.trans ((ptr0_eval E 1).trans hE).symm, trivial⟩)
      fun st' σ'' h' h1' h2' ↦ ?_
    rw [show 5300 + 5 * j = 5295 + 5 * (j + 1) by omega] at h'
    exact drop_inputs_from bs (j + 1) (by omega) (fun i b hi ↦ by
      have := hv (i + 1) b hi
      rwa [show j + (i + 1) + 1 = j + 1 + i + 1 by omega] at this) hin h' h1' h2' cont

/-- **The drop of the table sumcheck's inputs**, from its return: `bs` has the blocks of their twelve `Vec`s, and the array is at `p`. -/
theorem drop_inputs {bs : List (Option (BitVec 64 × Nat))} (hl : bs.length = 12) (hv : ∀ i b, bs[i]? = some b → VecIs d0 p (inputOff i) b)
    (h : Here' 5290 (blocksOf bs ++ (p, 576) :: own) (blocksOf bs ++ (p, 576) :: own) σ' st) (h14 : reg st.data .r14 = p)
    (cont : ∀ st' σ'', Here' 5353 own own σ'' st' → reg st'.data .rbx = freeAt → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  match bs, hl with
  | b :: bs, hl =>
    have e : blocksOf (b :: bs) ++ (p, 576) :: own = b.toList ++ (blocksOf bs ++ (p, 576) :: own) := by rw [blocksOf, List.flatMap_cons, List.append_assoc]
    rw [e] at h
    have hin : (p, 576) ∈ (p, 576) :: own := List.mem_cons_self
    refine drop_input H hpl hfree hSr h (List.mem_append_right _ hin) (o := 0) (by omega) (hv 0 _ rfl) okIn0 (fun E hE ↦ ⟨h14.trans ((ptr0_eval E 1).trans hE).symm, trivial⟩) fun st' σ'' h' h1 h2 ↦ ?_
    refine drop_inputs_from H hpl hfree hSr bs 0 (by simpa using hl) (fun i b hi ↦ by
      have := hv (i + 1) b hi
      rwa [show i + 1 = 0 + i + 1 by omega] at this) hin h' h1 h2 fun st' σ' h h1 h2 ↦ ?_
    refine go H hpl h.kept okArray [p] 0 rfl rfl h.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h.reach ⟨h1, h2, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun st'' G K ↦ ?_, trivial⟩
    exact Here.free H hfree hSr h (fun _ hb ↦ hb) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩) G K rfl rfl G.regs.2.1 fun st2 σ2 h2 hr _ ↦ cont st2 σ2 h2 ((hr .rbx rfl).trans G.regs.1)

/-! ## The columns -/

omit H hpl hfree hSr in
theorem loopR_saved : ∀ b, ∀ r ∈ loopR b, calleeSaved r.1 = true := by decide

/-- **The loop over the elements of one of the two `Vec`s of virtual columns**, from its head: the elements from the number `j` on are left, `es` their blocks. -/
theorem drop_loop (b : Bool) {ptr : BitVec 64} {z : Nat} {v : Nat → BitVec 64} : ∀ (es : List (Option (BitVec 64 × Nat))) (j : Nat) {st : MachineState} {σ' : RtState}, es ≠ [] → 24 * (j + es.length) ≤ z → (ptr, z) ∈ own →
    (∀ i b, es[i]? = some b → VecIs d0 ptr (24 * (j + i)) b) → Here' (at2 b 5391 5411) (blocksOf es ++ own) (blocksOf es ++ own) σ' st → AllOf (fun r ↦ reg st.data r.1 = val v r.2) (loopR b) →
    reg st.data (curR b) = ptr + BitVec.ofNat 64 (24 * j + 8) → reg st.data (cntR b) = BitVec.ofNat 64 es.length →
    (∀ st' σ'', Here' (at2 b 5397 5417) own own σ'' st' → AllOf (fun r ↦ reg st'.data r.1 = val v r.2) (loopR b) → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st
  | [], _, _, _, h0, _, _, _, _, _, _, _, _ => absurd rfl h0
  | e :: es, j, st, σ', _, hz, hin, hv, h, hk, hcu, hcn, cont => by
    have eb : blocksOf (e :: es) ++ own = e.toList ++ (blocksOf es ++ own) := by rw [blocksOf, List.flatMap_cons, List.append_assoc]
    rw [eb] at h
    rw [List.length_cons] at hz hcn
    have hin2 : (ptr, z) ∈ blocksOf es ++ own := List.mem_append_right _ hin
    have hin' : (ptr, z) ∈ e.toList ++ (blocksOf es ++ own) := List.mem_append_right _ hin2
    have hlt : es.length + 1 < 2 ^ 64 := by
      have := (own_live h.kept hin').2.2.2.1
      simp only at this
      omega
    obtain ⟨cap, p1, w1, w2, hb⟩ := (hv 0 _ rfl).keep fun i hi ↦ h.same _ hin' _ (inRange_lt' (by simp only; omega))
    obtain ⟨hs, ha⟩ := block_got H h.kept hin' free_sym (o := 24 * (j + 0)) (n := 24) (by simp only; omega) (by decide)
    have one : ∀ {t : Bool} {E : Env}, E.vars 25 = BitVec.ofNat 64 (es.length + 1) → (isE (.var 25) (.lit 1)).eval E = t → (t = true ↔ es = []) := fun {t E} h1 h2 ↦ by
      rw [isE_iff h2]
      show E.vars 25 = 1 ↔ _
      rw [h1, ← List.length_eq_zero_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (1 : BitVec 64).toNat = 1 from rfl] at this
      omega
    -- the next element
    have next : ∀ st' σ'', Here' (at2 b 5391 5411) (blocksOf es ++ own) (blocksOf es ++ own) σ'' st' → es ≠ [] → AllOf (fun r ↦ reg st'.data r.1 = val v r.2) (loopR b) →
        reg st'.data (curR b) = ptr + BitVec.ofNat 64 (24 * j + 8) + 24#64 → reg st'.data (cntR b) = BitVec.ofNat 64 es.length → Eventually (step1 Host.exe) R st' := fun st' σ'' h' h0 h1 h2 h3 ↦
      drop_loop b es (j + 1) h0 (by omega) hin (fun i b hi ↦ by
        have := hv (i + 1) b hi
        rwa [show j + (i + 1) = j + 1 + i by omega] at this) h' h1 (by rw [h2, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 8 + 24 = 24 * (j + 1) + 8 by omega]) h3 cont
    have hvs : ∀ {E : Env}, (E.vars 18 = v 18 ∧ E.vars 19 = v 19 ∧ E.vars 22 = v 22 ∧ E.vars 23 = v 23) → ∀ m : MachineData, AllOf (fun r ↦ reg m r.1 = r.2.eval E) (loopR b) ↔ AllOf (fun r ↦ reg m r.1 = val v r.2) (loopR b) := fun {E} hE m ↦ by
      obtain ⟨e1, e2, e3, e4⟩ := hE
      cases b
      · show (_ = E.vars 18 ∧ _ = E.vars 19 ∧ _ = E.vars 22 ∧ _ = E.vars 23 ∧ True) ↔ _
        rw [e1, e2, e3, e4]
        rfl
      · show (_ = E.vars 22 ∧ True) ↔ _
        rw [e3]
        rfl
    have cur : ptr + BitVec.ofNat 64 (24 * (j + 0)) + BitVec.ofNat 64 8 = ptr + BitVec.ofNat 64 (24 * j + 8) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    refine go H hpl h.kept (okHead b) [v 18, v 19, cap, p1, v 22, v 23, ptr + BitVec.ofNat 64 (24 * (j + 0)), BitVec.ofNat 64 (es.length + 1), gotAddr "free"] 0 rfl rfl h.pc hs ha (.inl rfl) h.reach
      (allOf_append.mpr ⟨(hvs ⟨rfl, rfl, rfl, rfl⟩ _).mpr hk, hcu.trans ?_, hcn, trivial⟩) ⟨?_, ?_, got_word h.kept free_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, trivial, rfl, trivial⟩ rfl
      ⟨fun st' G K ↦ ?_, fun st' G K ↦ ?_, fun st' G K ↦ ?_, trivial⟩
    · rw [← cur]
      show _ = Sym.eval _ (.ptr 1 ((8 : Nat) : Int))
      rw [ptr_eval]
      rfl
    · rw [← BitVec.add_zero (ptr + BitVec.ofNat 64 (24 * (j + 0)))] at w1
      exact w1
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc] at w2
      exact w2
    · obtain ⟨-, rfl⟩ := hb.resolve_right fun hx ↦ hx.1 ((isE_iff G.conds.1).mp rfl)
      obtain rfl := (one rfl G.conds.2.1).mp rfl
      exact cont st' σ' (h.leaf H (fun _ hb ↦ hb) G K rfl rfl) ((hvs ⟨rfl, rfl, rfl, rfl⟩ _).mp G.regs)
    · obtain ⟨-, rfl⟩ := hb.resolve_right fun hx ↦ hx.1 ((isE_iff G.conds.1).mp rfl)
      obtain ⟨r1, r2, r3, -⟩ := allOf_append.mp G.regs
      refine next st' σ' (h.leaf H (fun _ hb ↦ hb) G K rfl rfl) (fun hx ↦ absurd ((one rfl G.conds.2.1).mpr hx) (by decide)) ((hvs ⟨rfl, rfl, rfl, rfl⟩ _).mp r1) (r2.trans ?_) (r3.trans (pred_eval rfl))
      rw [← cur]
      show Sym.eval _ (.ptr 1 ((32 : Nat) : Int)) = _
      rw [ptr_eval]
      rw [BitVec.add_assoc _ (BitVec.ofNat 64 8)]
      rfl
    · have hc : cap ≠ 0 := fun hx ↦ absurd ((isE_iff G.conds.1).mpr hx) (by decide)
      obtain ⟨-, z', rfl⟩ := hb.resolve_left fun hx ↦ hc hx.1
      obtain ⟨r1, r2, r3, r4, -⟩ := allOf_append.mp G.regs
      refine Here.free H hfree hSr h (fun _ hb ↦ hb) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩) G K rfl rfl r4 fun st2 σ2 h2 hr _ ↦ ?_
      have c2 : reg st2.data (curR b) = ptr + BitVec.ofNat 64 (24 * j + 8) := (hr _ (by cases b <;> rfl)).trans (r2.trans ((ptr_eval _ 1 8).trans cur))
      have n2 : reg st2.data (cntR b) = BitVec.ofNat 64 (es.length + 1) := (hr _ (by cases b <;> rfl)).trans r3
      have k2 : AllOf (fun r ↦ reg st2.data r.1 = val v r.2) (loopR b) := allOf_of_forall fun r hr' ↦ (hr _ (loopR_saved b r hr')).trans (mem_of_allOf ((hvs ⟨rfl, rfl, rfl, rfl⟩ _).mp r1) hr')
      refine go H hpl h2.kept (okNext b) [v 18, v 19, 0, 0, v 22, v 23, ptr + BitVec.ofNat 64 (24 * j + 8), BitVec.ofNat 64 (es.length + 1)] 0 rfl rfl h2.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h2.reach
        (allOf_append.mpr ⟨(hvs ⟨rfl, rfl, rfl, rfl⟩ _).mpr k2, c2, n2, trivial⟩) trivial rfl trivial trivial trivial ⟨trivial, trivial, trivial⟩ rfl ⟨fun st3 G K ↦ ?_, fun st3 G K ↦ ?_, trivial⟩
      · obtain rfl := (one rfl G.conds.1).mp rfl
        exact cont st3 σ2 (h2.leaf H (fun _ hb ↦ hb) G K rfl rfl) ((hvs ⟨rfl, rfl, rfl, rfl⟩ _).mp G.regs)
      · obtain ⟨r1, r2, r3, -⟩ := allOf_append.mp G.regs
        refine next st3 σ2 (h2.leaf H (fun _ hb ↦ hb) G K rfl rfl) (fun hx ↦ absurd ((one rfl G.conds.1).mpr hx) (by decide)) ((hvs ⟨rfl, rfl, rfl, rfl⟩ _).mp r1) (r2.trans ?_) (r3.trans (pred_eval rfl))
        rw [ad_eval, BitVec.add_comm]
        rfl

omit H hpl hfree hSr in
/-- The state, seen from its own memory. -/
theorem Here.rebase {kp : List (BitVec 64 × Nat)} (h : Here' i own kp σ' st) : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] st.data.dmem i own own σ' st :=
  ⟨h.pc, h.kept, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, h.reach⟩

omit H hpl hfree hSr in
theorem fws_in {d : DataMem} {E : Env} : ∀ (n o g : Nat), (∀ j < n, WordAt d (fr m0 (o + 8 * j)) 8 (E.vars (g + j)).toNat) → AllOf (fun w ↦ WordAt d (place m0 E w) w.n (w.v.eval E).toNat) (fws o g n)
  | 0, _, _, _ => trivial
  | n + 1, o, g, h => ⟨h 0 (by omega), fws_in n (o + 8) (g + 1) fun j hj ↦ by
      have := h (j + 1) (by omega)
      rwa [show o + 8 * (j + 1) = o + 8 + 8 * j by omega, show g + (j + 1) = g + 1 + j by omega] at this⟩

omit H hpl hfree hSr in
theorem fws_out {d : DataMem} {E : Env} : ∀ (n o g : Nat), AllOf (fun w ↦ WordAt d (place m0 E w) 8 (w.v.eval E).toNat) (fws o g n) → ∀ j < n, WordAt d (fr m0 (o + 8 * j)) 8 (E.vars (g + j)).toNat
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, o, g, h, j, hj => match j with
    | 0 => h.1
    | j + 1 => by
      have := fws_out n (o + 8) (g + 1) h.2 j (by omega)
      rwa [show o + 8 + 8 * j = o + 8 * (j + 1) by omega, show g + 1 + j = g + (j + 1) by omega] at this

omit hpl hfree hSr in
/-- Each word of the frame has a value. -/
theorem fr_word {own' : List (BitVec 64 × Nat)} (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own' st.data) {o : Nat} (ho : o + 8 ≤ 2888) : ∃ v : BitVec 64, WordAt st.data.dmem (fr m0 o) 8 v.toNat := by
  refine ⟨BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 o) 8), fun i hi ↦ ?_, ?_⟩
  · have := frameReg_map H h (o + 8 + i) (by show _ < 2896; omega)
    rw [show BitVec.ofNat 64 (o + 8 + i) = BitVec.ofNat 64 (o + 8) + BitVec.ofNat 64 i from BitVec.ofNat_add _ _, ← BitVec.add_assoc, H.xslot] at this
    exact this
  · have h2 : wordOf st.data.dmem (fr m0 o) 8 < 256 ^ 8 := wordOf_lt_pow _ _ _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h2 (by decide))]

omit H hpl hfree hSr in
/-- Words that are the same have the same bytes. -/
theorem bytes_eq {d d' : DataMem} {o o' n : Nat} {u : Nat → BitVec 64} (h : ∀ j < n, WordAt d (fr m0 (o + 8 * j)) 8 (u j).toNat) (h' : ∀ j < n, WordAt d' (fr m0 (o' + 8 * j)) 8 (u j).toNat) :
    ∀ i < 8 * n, d'.get? (fr m0 (o' + i)) = d.get? (fr m0 (o + i)) := fun i hi ↦ by
  have e1 := (h (i / 8) (by omega)).byte (i := i % 8) (by omega)
  have e2 := (h' (i / 8) (by omega)).byte (i := i % 8) (by omega)
  rw [← fr_add, show o + 8 * (i / 8) + i % 8 = o + i by omega] at e1
  rw [← fr_add, show o' + 8 * (i / 8) + i % 8 = o' + i by omega] at e2
  exact e2.trans e1.symm

/-- **The drop of the elements of one of the two `Vec`s of virtual columns**: the code is at the loop's head, or, with no element, after it. -/
theorem drop_elems (b : Bool) {ptr : BitVec 64} {es : List (Option (BitVec 64 × Nat))} {v : Nat → BitVec 64} (hel : ∀ i b, es[i]? = some b → VecIs d0 ptr (24 * i) b) (hro : es ≠ [] → ∃ z, (ptr, z) ∈ own ∧ 24 * es.length ≤ z)
    (h : Here' (if es = [] then at2 b 5397 5417 else at2 b 5391 5411) (blocksOf es ++ own) (blocksOf es ++ own) σ' st) (hk : AllOf (fun r ↦ reg st.data r.1 = val v r.2) (loopR b))
    (hc : es ≠ [] → reg st.data (curR b) = 8#64 + ptr ∧ reg st.data (cntR b) = BitVec.ofNat 64 es.length)
    (cont : ∀ st' σ'', Here' (at2 b 5397 5417) own own σ'' st' → AllOf (fun r ↦ reg st'.data r.1 = val v r.2) (loopR b) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  by_cases h0 : es = []
  · subst h0
    exact cont st σ' h hk
  · rw [ite_eq_right h0] at h
    obtain ⟨z, hz, hl⟩ := hro h0
    obtain ⟨h2, h3⟩ := hc h0
    exact drop_loop H hpl hfree hSr b es 0 h0 (by omega) hz (fun i b hi ↦ by rw [Nat.zero_add]; exact hel i b hi) h hk (h2.trans (BitVec.add_comm _ _)) h3 cont

omit H hpl hfree hSr in
theorem VecIs.same {d d' : DataMem} {own' : List (BitVec 64 × Nat)} (hs : OwnSame own' d d') {o z : Nat} {b : Option (BitVec 64 × Nat)} (hm : (p, z) ∈ own') (ho : o + 16 ≤ z) (h : VecIs d p o b) : VecIs d' p o b :=
  h.keep fun i hi ↦ hs _ hm _ (inRange_lt' (by simp only; omega))

/-- **The drop of the columns' slices and of the two `Vec`s of virtual columns.** -/
theorem drop_columns {sl : BitVec 64} {zs : Nat} {ca pa cb pb : BitVec 64} {ea eb : List (Option (BitVec 64 × Nat))} {oa ob : Option (BitVec 64 × Nat)}
    (h : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] d0 5353 ((sl, zs) :: (blocksOf ea ++ (oa.toList ++ (blocksOf eb ++ (ob.toList ++ own))))) ((sl, zs) :: (blocksOf ea ++ (oa.toList ++ (blocksOf eb ++ (ob.toList ++ own))))) σ' st)
    (hbx : reg st.data .rbx = freeAt) (hs : WordAt d0 (fr m0 120) 8 sl.toNat) (hA : VecVecIs d0 m0 1848 ca pa ea oa) (hB : VecVecIs d0 m0 1872 cb pb eb ob)
    (cont : ∀ st' σ'', Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 movedL d0 5422 own own σ'' st' → (∀ i < 120, st'.data.dmem.get? (fr m0 (320 + i)) = d0.get? (fr m0 (480 + i))) →
      (∀ i < 24, st'.data.dmem.get? (fr m0 (816 + i)) = d0.get? (fr m0 (1712 + i))) → EmptyAt st'.data.dmem m0 1848 → EmptyAt st'.data.dmem m0 1872 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have la : ea.length < 2 ^ 64 := by have := wordOf_lt_pow d0 (fr m0 (1848 + 16)) 8; rw [hA.len.2] at this; exact Nat.lt_of_lt_of_le this (by decide)
  have lb : eb.length < 2 ^ 64 := by have := wordOf_lt_pow d0 (fr m0 (1872 + 16)) 8; rw [hB.len.2] at this; exact Nat.lt_of_lt_of_le this (by decide)
  have nl : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun hn ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have nz : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n = 0 ↔ n = 0) := fun hn ↦ ⟨fun h ↦ by have := congrArg BitVec.toNat h; rwa [nl hn] at this, fun h ↦ by rw [h]; rfl⟩
  have wd : ∀ {o v : Nat}, o + 8 ≤ 2888 → WordAt d0 (fr m0 o) 8 v → WordAt st.data.dmem (fr m0 o) 8 v := fun ho hw ↦ h.frame.word rfl ho hw
  choose! u hu using fun (j : Nat) (hj : j < 15) ↦ fr_word H h.kept (o := 480 + 8 * j) (by omega)
  choose! t ht using fun (j : Nat) (hj : j < 3) ↦ fr_word H h.kept (o := 1712 + 8 * j) (by omega)
  let vs : List (BitVec 64) := [ca, pa, BitVec.ofNat 64 ea.length, cb, pb, BitVec.ofNat 64 eb.length, u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8, u 9, u 10, u 11, u 12, u 13, u 14, t 0, t 1, t 2, sl]
  have gu : ∀ j < 15, ghosts m0 vs (24 + j) = u j := fun j hj ↦ by interval_cases j <;> rfl
  have gt : ∀ j < 3, ghosts m0 vs (39 + j) = t j := fun j hj ↦ by interval_cases j <;> rfl
  refine go H hpl h.kept okMove vs 0 rfl rfl h.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h.reach ⟨hbx, trivial⟩
    (allOf_append.mpr ⟨allOf_append.mpr ⟨allOf_append.mpr ⟨⟨wd (Nat.le_of_ble_eq_true rfl) hA.capW, wd (Nat.le_of_ble_eq_true rfl) hA.buf, ?_, wd (Nat.le_of_ble_eq_true rfl) hB.capW, wd (Nat.le_of_ble_eq_true rfl) hB.buf, ?_, trivial⟩, fws_in 15 480 24 fun j hj ↦ ?_⟩, fws_in 3 1712 39 fun j hj ↦ ?_⟩,
      wd (Nat.le_of_ble_eq_true rfl) hs, trivial⟩) rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (BitVec.ofNat 64 ea.length).toNat
    rw [nl la]
    exact wd (Nat.le_of_ble_eq_true rfl) hA.len
  · show WordAt _ _ 8 (BitVec.ofNat 64 eb.length).toNat
    rw [nl lb]
    exact wd (Nat.le_of_ble_eq_true rfl) hB.len
  · show WordAt _ _ 8 (ghosts m0 vs (24 + j)).toNat
    rw [gu j hj]
    exact hu j hj
  · show WordAt _ _ 8 (ghosts m0 vs (39 + j)).toNat
    rw [gt j hj]
    exact ht j hj
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := G1.regs
  obtain ⟨w192, ww⟩ := G1.words
  obtain ⟨wu, wt⟩ := allOf_append.mp ww
  have hm : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 movedL d0 5353 _ _ σ' st := ⟨h.pc, h.kept, h.frame.mono (by rfl), h.same, h.reach⟩
  refine Here.free H hfree hSr hm (fun _ hb ↦ hb) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩) G1 K1 rfl rfl g6 fun s2 σ2 h2 hr2 hw2 ↦ ?_
  have mu : ∀ j < 15, WordAt s2.data.dmem (fr m0 (320 + 8 * j)) 8 (u j).toNat := fun j hj ↦ hw2 _ _ (by omega) (by
    have := fws_out 15 320 24 wu j hj
    change WordAt _ _ 8 (ghosts m0 vs (24 + j)).toNat at this
    rwa [gu j hj] at this)
  have mt : ∀ j < 3, WordAt s2.data.dmem (fr m0 (816 + 8 * j)) 8 (t j).toNat := fun j hj ↦ hw2 _ _ (by omega) (by
    have := fws_out 3 816 39 wt j hj
    change WordAt _ _ 8 (ghosts m0 vs (39 + j)).toNat at this
    rwa [gt j hj] at this)
  have w2 : WordAt s2.data.dmem (fr m0 192) 8 cb.toNat := hw2 _ _ (by omega) w192
  have bu := bytes_eq (fun j hj ↦ hu j hj) mu
  have bt := bytes_eq (fun j hj ↦ ht j hj) mt
  have su : ∀ i < 120, st.data.dmem.get? (fr m0 (480 + i)) = d0.get? (fr m0 (480 + i)) := fun i hi ↦ h.frame _ (by omega) fun _ hr ↦ absurd hr List.not_mem_nil
  have st' : ∀ i < 24, st.data.dmem.get? (fr m0 (1712 + i)) = d0.get? (fr m0 (1712 + i)) := fun i hi ↦ h.frame _ (by omega) fun _ hr ↦ absurd hr List.not_mem_nil
  have lmem : ∀ {ptr : BitVec 64} {cap : BitVec 64} {o : Nat} {es : List (Option (BitVec 64 × Nat))} {ob : Option (BitVec 64 × Nat)}, VecVecIs d0 m0 o cap ptr es ob → ∀ {l : List (BitVec 64 × Nat)}, (∀ c ∈ ob.toList, c ∈ l) →
      es ≠ [] → ∃ z, (ptr, z) ∈ l ∧ 24 * es.length ≤ z := fun hV l hl h0 ↦ by
    obtain ⟨z, rfl, hz⟩ := hV.room h0
    exact ⟨z, hl _ (by simp), hz⟩
  have elms : ∀ {ptr : BitVec 64} {cap : BitVec 64} {o : Nat} {es : List (Option (BitVec 64 × Nat))} {ob : Option (BitVec 64 × Nat)}, VecVecIs d0 m0 o cap ptr es ob → ∀ {l : List (BitVec 64 × Nat)} {d : DataMem}, (∀ c ∈ ob.toList, c ∈ l) →
      OwnSame l d0 d → ∀ i b, es[i]? = some b → VecIs d ptr (24 * i) b := fun hV l d hl hs i b hi ↦ by
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨z, hz, hle⟩ := lmem hV hl (fun hx ↦ by rw [hx] at hlt; exact absurd hlt (Nat.not_lt_zero _))
    exact (hV.elems i b hi).same hs hz (by omega)
  -- from the empty `Vec`s on
  have rest : ∀ s3, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [(1848, 1896)] s2.data.dmem (if ea = [] then 5397 else 5391) (blocksOf ea ++ (oa.toList ++ (blocksOf eb ++ (ob.toList ++ own)))) (blocksOf ea ++ (oa.toList ++ (blocksOf eb ++ (ob.toList ++ own)))) σ2 s3 →
      EmptyAt s3.data.dmem m0 1848 → EmptyAt s3.data.dmem m0 1872 → WordAt s3.data.dmem (fr m0 192) 8 cb.toNat → AllOf (fun r ↦ reg s3.data r.1 = val (ghosts m0 vs) r.2) colR →
      (ea ≠ [] → reg s3.data .r15 = 8#64 + pa ∧ reg s3.data .rbp = BitVec.ofNat 64 ea.length) → Eventually (step1 Host.exe) R s3 := fun s3 h3 e1 e2 w3 k3 c3 ↦ by
    have same3 : OwnSame (blocksOf ea ++ (oa.toList ++ (blocksOf eb ++ (ob.toList ++ own)))) d0 s3.data.dmem := h2.same.trans h3.same
    have fin : ∀ s4 σ4, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] s3.data.dmem 5422 own own σ4 s4 → Eventually (step1 Host.exe) R s4 := fun s4 σ4 h4 ↦ by
      have hw : ∀ {o v : Nat}, o + 8 ≤ 2888 → WordAt s3.data.dmem (fr m0 o) 8 v → WordAt s4.data.dmem (fr m0 o) 8 v := fun ho hw ↦ h4.frame.word rfl ho hw
      have h5 := frSame_add h3.frame h4.frame rfl
      exact cont s4 σ4 ⟨h4.pc, h4.kept, frSame_add h2.frame h5 rfl, (same3.sub fun c hc ↦ by simp [hc]).trans h4.same, h4.reach⟩ (fun i hi ↦ (h5 _ (by omega) (by simp; omega)).trans ((bu i hi).trans (su i hi)))
        (fun i hi ↦ (h5 _ (by omega) (by simp; omega)).trans ((bt i hi).trans (st' i hi))) ⟨hw (by omega) e1.1, hw (by omega) e1.2.1, hw (by omega) e1.2.2⟩ ⟨hw (by omega) e2.1, hw (by omega) e2.2.1, hw (by omega) e2.2.2⟩
    refine drop_elems H hpl hfree hSr false (ptr := pa) (v := ghosts m0 vs) (elms hA (fun c hc ↦ by simp [hc]) same3) (lmem hA fun c hc ↦ by simp [hc]) h3.rebase k3 c3 fun s4 σ4 h4 k4 ↦ ?_
    -- the second `Vec`
    have second : ∀ s5 σ5, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] s3.data.dmem 5402 (blocksOf eb ++ (ob.toList ++ own)) (blocksOf eb ++ (ob.toList ++ own)) σ5 s5 → reg s5.data .rbx = pb → reg s5.data .r12 = BitVec.ofNat 64 eb.length →
        Eventually (step1 Host.exe) R s5 := fun s5 σ5 h5 r1 r2 ↦ by
      have last : ∀ s6 σ6, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] s3.data.dmem 5417 (ob.toList ++ own) (ob.toList ++ own) σ6 s6 → AllOf (fun r ↦ reg s6.data r.1 = val (ghosts m0 vs) r.2) (loopR true) →
          Eventually (step1 Host.exe) R s6 := fun s6 σ6 h6 k6 ↦ by
        obtain ⟨hs, ha⟩ := got_only H h6.kept free_sym
        refine go H hpl h6.kept okOuterB [0, 0, cb, pb, 0, 0, gotAddr "free"] 0 rfl rfl h6.pc hs ha (.inl rfl) h6.reach ⟨k6.1, trivial⟩ ⟨h6.frame.word rfl (Nat.le_of_ble_eq_true rfl) w3, got_word h6.kept free_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, rfl, trivial⟩ rfl
          ⟨fun s7 G K ↦ ?_, fun s7 G K ↦ ?_, trivial⟩
        · obtain ⟨-, rfl⟩ := hB.outer.resolve_right fun hx ↦ hx.1 ((isE_iff G.conds.1).mp rfl)
          exact fin s7 σ6 (h6.leaf H (fun _ hb ↦ hb) G K rfl rfl)
        · obtain ⟨-, z, rfl⟩ := hB.outer.resolve_left fun hx ↦ absurd ((isE_iff G.conds.1).mpr hx.1) (by decide)
          exact Here.free H hfree hSr h6 (fun _ hb ↦ hb) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩) G K rfl rfl G.regs.1 fun s8 σ8 h8 _ _ ↦ fin s8 σ8 h8
      have same5 : OwnSame (ob.toList ++ own) d0 s3.data.dmem := same3.sub fun c hc ↦ by
        rcases List.mem_append.mp hc with hc | hc <;> simp [hc]
      have step : ∀ s6, Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] s3.data.dmem (if eb = [] then 5417 else 5411) (blocksOf eb ++ (ob.toList ++ own)) (blocksOf eb ++ (ob.toList ++ own)) σ5 s6 → reg s6.data .rbx = pb →
          (eb ≠ [] → reg s6.data .r14 = 8#64 + pb ∧ reg s6.data .r12 = BitVec.ofNat 64 eb.length) → Eventually (step1 Host.exe) R s6 := fun s6 h6 r1 r2 ↦
        drop_elems H hpl hfree hSr true (ptr := pb) (v := ghosts m0 vs) (elms hB (fun c hc ↦ List.mem_append_left _ hc) same5) (lmem hB fun c hc ↦ List.mem_append_left _ hc) h6 ⟨r1, trivial⟩ r2 last
      refine go H hpl h5.kept okTest [0, 0, 0, 0, pb, BitVec.ofNat 64 eb.length] 0 rfl rfl h5.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h5.reach ⟨r1, r2, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, trivial, trivial⟩ rfl
        ⟨fun s6 G K ↦ ?_, fun s6 G K ↦ ?_, trivial⟩
      · have h0 : eb = [] := List.length_eq_zero_iff.mp ((nz lb).mp ((isZ_iff G.conds.1).mp rfl))
        exact step s6 (by rw [ite_eq_left h0]; exact h5.leaf H (fun _ hb ↦ hb) G K rfl rfl) G.regs.1 fun hx ↦ absurd h0 hx
      · have h0 : eb ≠ [] := fun hx ↦ absurd ((isZ_iff G.conds.1).mpr ((nz lb).mpr (List.length_eq_zero_iff.mpr hx))) (by decide)
        exact step s6 (by rw [ite_eq_right h0]; exact h5.leaf H (fun _ hb ↦ hb) G K rfl rfl) G.regs.1 fun _ ↦ ⟨G.regs.2.2.1.trans (ad_eval _ _ _), G.regs.2.1⟩
    obtain ⟨hs, ha⟩ := got_only H h4.kept free_sym
    refine go H hpl h4.kept okOuterA [ca, pa, 0, 0, pb, BitVec.ofNat 64 eb.length, gotAddr "free"] 0 rfl rfl h4.pc hs ha (.inl rfl) h4.reach ⟨k4.1, k4.2.1, k4.2.2.1, k4.2.2.2.1, trivial⟩ ⟨got_word h4.kept free_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial
      ⟨trivial, rfl, trivial⟩ rfl ⟨fun s5 G K ↦ ?_, fun s5 G K ↦ ?_, trivial⟩
    · obtain ⟨-, rfl⟩ := hA.outer.resolve_right fun hx ↦ hx.1 ((isZ_iff G.conds.1).mp rfl)
      exact second s5 σ4 (h4.leaf H (fun _ hb ↦ hb) G K rfl rfl) G.regs.1 G.regs.2.1
    · obtain ⟨-, z, rfl⟩ := hA.outer.resolve_left fun hx ↦ absurd ((isZ_iff G.conds.1).mpr hx.1) (by decide)
      exact Here.free H hfree hSr h4 (fun _ hb ↦ hb) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩) G K rfl rfl G.regs.2.2.1 fun s6 σ6 h6 hr _ ↦ second s6 σ6 h6 ((hr .rbx rfl).trans G.regs.1) ((hr .r12 rfl).trans G.regs.2.1)
  have h2' : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [(1848, 1896)] s2.data.dmem 5376 (blocksOf ea ++ (oa.toList ++ (blocksOf eb ++ (ob.toList ++ own)))) (blocksOf ea ++ (oa.toList ++ (blocksOf eb ++ (ob.toList ++ own)))) σ2 s2 := ⟨h2.pc, h2.kept, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, h2.reach⟩
  refine go H hpl h2.kept okEmpty [ca, pa, BitVec.ofNat 64 ea.length, cb, pb, BitVec.ofNat 64 eb.length] 0 rfl rfl h2.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h2.reach
    ⟨(hr2 .r13 rfl).trans g1, (hr2 .r14 rfl).trans g2, (hr2 .rbx rfl).trans g3, (hr2 .r12 rfl).trans g4, (hr2 .rbp rfl).trans g5, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, trivial, trivial⟩ rfl ⟨fun s3 G K ↦ ?_, fun s3 G K ↦ ?_, trivial⟩
  · have h0 : ea = [] := List.length_eq_zero_iff.mp ((nz la).mp ((isZ_iff G.conds.1).mp rfl))
    obtain ⟨x1, x2, x3, x4, x5, x6, -⟩ := G.words
    have h3 := h2'.leaf H (fun _ hb ↦ hb) G K rfl rfl
    exact rest s3 (by rw [ite_eq_left h0]; exact h3) ⟨x1, x2, x3⟩ ⟨x4, x5, x6⟩ (h3.frame.word rfl (by omega) w2) ⟨G.regs.1, G.regs.2.1, G.regs.2.2.1, G.regs.2.2.2.1, trivial⟩ fun hx ↦ absurd h0 hx
  · have h0 : ea ≠ [] := fun hx ↦ absurd ((isZ_iff G.conds.1).mpr ((nz la).mpr (List.length_eq_zero_iff.mpr hx))) (by decide)
    obtain ⟨x1, x2, x3, x4, x5, x6, -⟩ := G.words
    obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := G.regs
    have h3 := h2'.leaf H (fun _ hb ↦ hb) G K rfl rfl
    exact rest s3 (by rw [ite_eq_right h0]; exact h3) ⟨x1, x2, x3⟩ ⟨x4, x5, x6⟩ (h3.frame.word rfl (by omega) w2) ⟨r1, r2, r3, r4, trivial⟩ fun _ ↦ ⟨r6.trans (ad_eval _ _ _), r5⟩

end

#guard_axioms drop_inputs
#guard_axioms drop_columns

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
