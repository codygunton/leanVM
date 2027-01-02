module

public import ProverAsm.Bus.X64.LeafFns.AddMain

/-!
# `leaf::add_term` meets its contract

- `entry_step`: the entry, to the append (no term in the list) or to the head of the loop for the term's kind of source;
- `loop`: the search, to the function's end;
- `addTo`: `AddTo`, from `grow_one`'s contract. The function has no stop of its own.
-/

namespace ProverAsm.Bus.X64.LeafFns.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks inRegions_nil vblk null_test)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq load_usize)
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt)
open ProverAsm.Model.Bus.Leaves (Term Source addTerm)
open ProverAsm.Bus.X64.Balance.Steps (SrcW tagOf limbW term_loads term_move shl4_ofNat addTerm_push)
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option linter.unusedSectionVars false

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ : RtState} {m : MachineData} {gv r0 : List Blk}
  {ts : Array Term} {t : Term} {tp : BitVec 64} {cap : Nat} {g : Nat → BitVec 64} {st : MachineState}

theorem uq {d : DataMem} {a : BitVec 64} {n m : Nat} (h : UsizeAt d a n) (h' : UsizeAt d a m) : n = m := by
  have h1 := ProverAsm.Bus.X64.word_of_usizeAt h
  rw [ProverAsm.Bus.X64.word_of_usizeAt h'] at h1
  exact (ProverAsm.Bus.X64.Balance.Steps.ofNat_inj h'.1 h.1 h1).symm

/-- **The search**, from element `i`. -/
theorem loop (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok) (hS : Sc + 32 ≤ S) (hgr : GrowTo Stp rt Sc)
    (R : Room ts.size tp cap) (h51 : ts.size < 2 ^ 51)
    (hob : ∀ a, InRange (reg m .rdi) 24 a → ¬ scratchRet m S a) (hnw : NoWrap (reg m .rdi) 24) :
    ∀ (n i : Nat) (g : Nat → BitVec 64) (st : MachineState), ts.size - i = n → i < ts.size →
      (∀ j (h : j < ts.size), j < i → ts[j].1 ≠ t.1) →
      AtO (pm rt S σ m gv r0) k 3 [1] (hc (tagOf t.1)) (fun _ ↦ vblk tp 48 cap) (HeadP ts t tp cap i) g st →
      Eventually (step1 Host.exe) (Done Stp rt S σ m gv ts t) st
  | 0, i, _, _, e, hi, _, _ => absurd hi (by omega)
  | n + 1, i, g, st, e, hi, hno, hA => by
    refine Eventually.bind (scan_step hp C R hi hA) fun st1 h ↦ ?_
    have hno' : ts[i].1 ≠ t.1 → ∀ j (h : j < ts.size), j < i + 1 → ts[j].1 ≠ t.1 := fun h0 j hj hlt ↦ by
      rcases Nat.lt_or_ge j i with h | h
      · exact hno j hj h
      · obtain rfl : j = i := by omega
        exact h0
    rcases h with ⟨h0, ⟨hl, g', hB⟩ | ⟨hl, g', hB⟩⟩ | ⟨h0, g', hB⟩
    · exact end_step hp C hS hgr R h51 (addTerm_push fun j hj ↦ hno' h0 j hj (by omega)) hob hnw hB
    · exact loop hp C hS hgr R h51 hob hnw n (i + 1) g' st1 (by omega) hl (hno' h0) hB
    · exact found_step hp C R hi h0 hno hB

/-- **`add_term` meets its contract.** -/
theorem addTo (hp : Placed code k) (hS : Sc + 32 ≤ S) (hgr : GrowTo Stp rt Sc) : AddTo Stp rt S := by
  intro ts t tp cap σ m ⟨hcall, hterms, hcap, htm, h51⟩
  rw [show Kraken.label! addTermLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := hcall.pm (F := 32) (wl := [(reg m .rdi, 24)]) (by omega) fun b hb ↦ by
    rw [List.mem_singleton] at hb
    subst hb
    exact List.mem_cons_self
  replace C : (pm rt S σ m (vblk tp 48 cap) r0).Ok := C
  have hob : ObjOk (pm rt S σ m (vblk tp 48 cap) r0) [(.rdi, 24), (.rsi, 48)] [1] := hcall.obj fun r hr ↦ by
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨0, _, rfl, rfl, List.mem_singleton_self _⟩
  obtain ⟨-, hnw, hbv⟩ := hob.each (reg m .rdi, 24) List.mem_cons_self
  have hoff : ∀ a, InRange (reg m .rdi) 24 a → ¬ scratchRet m S a := fun a ha ↦ (hbv a ha).2.2.1
  obtain ⟨⟨cap', u0, u1, u2, v1, v2, v3, v4⟩, harr⟩ := hterms
  obtain rfl : cap' = cap := uq u0 hcap
  have R : Room ts.size tp cap' := ⟨v1, v2, v3, v4, by
    rcases Nat.eq_zero_or_pos cap' with h | h
    · rw [h]
      exact tp.isLt
    · have hl : (tp, 48 * cap') ∈ σ.live := C.live.mem_iff.mpr (List.mem_append_left _ (by
        show _ ∈ vblk tp 48 cap'
        rw [vblk_pos h]
        exact List.mem_singleton_self _))
      exact (hcall.pre.2.2.1.2.2 _ hl).2.2.2.2.2⟩
  have hA := AtO.start (k := k) (syms := []) (ret := 0) (ro := [2]) (cs := []) (bd := []) (P := fun _ d ↦ Arr d tp ts) C hob
    (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (by show 8 ≤ 32; decide) fun d hd ↦ Arr.move R harr hd
  replace hA : AtO (pm rt S σ m (vblk tp 48 cap') r0) k 3 [1] e0 (fun _ ↦ vblk tp 48 cap') (fun _ d ↦ Arr d tp ts)
    (startG (pm rt S σ m (vblk tp 48 cap') r0) [] []) ⟨m, Host.addrOf k⟩ := hA
  generalize startG (pm rt S σ m (vblk tp 48 cap') r0) [] [] = g at hA
  have h1 : (e0.regions g)[1]? = some (reg m .rdi, 24) := by
    show some (g 5, 24) = _
    rw [show g 5 = reg m .rdi from hA.fixed.regs .rdi]
  have h2 : (e0.regions g)[2]? = some (reg m .rsi, 48) := by
    show some (g 4, 48) = _
    rw [show g 4 = reg m .rsi from hA.fixed.regs .rsi]
  have b1 : (e0.envAt k g m).base 1 = reg m .rdi := Env.base_eq h1
  have b2 : (e0.envAt k g m).base 2 = reg m .rsi := Env.base_eq h2
  obtain ⟨hsw, -, hco⟩ := term_loads (env := e0.envAt k g m) (r := 2) (v := t) (by rw [b2]; exact htm)
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  have hlt : tagOf t.1 < 3 := by rcases t.1 with _ | _ | _ <;> simp only [tagOf] <;> decide
  have htag : UsizeAt m.dmem (reg m .rsi) (tagOf t.1) := by
    have h := htm.1
    revert h
    generalize t.1 = s
    rcases s with a | ⟨a, b⟩ | _ <;> intro h
    · exact h.1
    · exact h.1
    · exact h
  have hE : AtO (pm rt S σ m (vblk tp 48 cap') r0) k 3 [1] (e1 (tagOf t.1)) (fun _ ↦ vblk tp 48 cap') (fun _ d ↦ Arr d tp ts) g
      ⟨m, Host.addrOf k⟩ :=
    AtO.learnLd (AtO.learnLd (hA.learn [⟨2, 0, 8, .lit (tagOf t.1)⟩] fun w hw ↦ by
      obtain rfl := List.mem_singleton.mp hw
      refine ⟨rfl, ?_⟩
      show UsizeAt m.dmem (off ((e0.envAt k g m).base 2) 0) (BitVec.ofNat 64 (tagOf t.1)).toNat
      rw [b2, hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact htag) h1 (os := [0, 8, 16]) (by decide)) h2 (os := [8, 16, 24, 32, 40]) (by decide)
  have l0 : (e0.envAt k g m).load 1 0 8 = BitVec.ofNat 64 cap' := load_usize (by rw [b1]; exact (congrArg (fun a ↦ UsizeAt m.dmem a cap') (hz (reg m .rdi))).mpr u0)
  have l1 : (e0.envAt k g m).load 1 8 8 = tp := by
    rw [load_usize (v := tp.toNat) (by rw [b1]; exact u1), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l2 : (e0.envAt k g m).load 1 16 8 = BitVec.ofNat 64 ts.size := load_usize (by rw [b1]; exact u2)
  -- the ghosts at either cut after the entry
  have hL : ∀ g' : Nat → BitVec 64, (∀ q ∈ σ32 (tagOf t.1), g' q.1 = q.2.eval (e0.envAt k g m)) → Ld ts.size t tp cap' g' :=
    fun g' h ↦ by
      simp only [σ32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
      obtain ⟨q30, q40, q33, q50, q51, q52, q53, q54, q55⟩ := h
      refine ⟨q30.trans l0, q40.trans l1, q33.trans l2, ?_, fun j hj ↦ ?_⟩
      · rw [q50, q51, q52]
        revert hsw
        generalize t.1 = s
        rcases s with a | ⟨a, b⟩ | _ <;> intro hsw
        · exact ⟨rfl, hsw.2⟩
        · exact ⟨rfl, hsw.2⟩
        · exact rfl
      · interval_cases j
        · exact q53.trans (hco 0 (by decide))
        · exact q54.trans (hco 1 (by decide))
        · exact q55.trans (hco 2 (by decide))
  have hn64 : 48 * ts.size < 2 ^ 64 := by omega
  have hnb : nb.eval (e0.envAt k g m) = BitVec.ofNat 64 (48 * ts.size) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 ((e0.envAt k g m).load 1 16 8) (BitVec.ofNat 64 4))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 ((e0.envAt k g m).load 1 16 8) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)) = _
    rw [l2, shl4_ofNat (by omega), mul_eq, add_eq, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    omega
  have hemp : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval (e0.envAt k g m) = b →
      (ts.size = 0 ↔ b = true) := fun {b} h ↦ by
    have h3 := null_test _ h
    rw [← h3, show (Sym.load 1 16 8).eval (e0.envAt k g m) = _ from l2]
    exact ⟨fun e ↦ by rw [e]; rfl, fun e ↦ ProverAsm.Bus.X64.Balance.Steps.ofNat_inj (by omega) (by decide) e⟩
  have toEnd : ∀ {Sy : SState} {st1 : MachineState}, eg (e1 (tagOf t.1)) c32 (σ32 (tagOf t.1)) Sy [(0, 0, 32)] = true →
      Match (e0.envAt k g m) Sy st1.data → st1.pc = Host.addrOf (k + 32) → ts.size = 0 →
      Eventually (step1 Host.exe) (Done Stp rt S σ m (vblk tp 48 cap') ts t) st1 := fun {Sy st1} hck hm hpc h0 ↦ by
    rw [eg, Bool.and_eq_true] at hck
    refine end_step hp C hS hgr R h51 (addTerm_push fun j hj ↦ absurd hj (by omega)) hoff hnw
      (AtO.edge (B := c32) (σs := σ32 (tagOf t.1)) (bl' := fun _ ↦ vblk tp 48 cap') (P' := EndP ts t tp cap') C hE hm hpc hck.1 hck.2
        fun σ' H' ↦ H'.move .rfl opIn_nil fun d hd ↦ ⟨hL _ ?_, H'.box d fun a ha _ ↦ hd a ha inRegions_nil⟩)
    simp only [σ32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have toHead : ∀ {Sy : SState} {st1 : MachineState},
      eg (e1 (tagOf t.1)) (hc (tagOf t.1)) (σ0 (tagOf t.1)) Sy [(0, 0, 32)] = true →
      Match (e0.envAt k g m) Sy st1.data → st1.pc = Host.addrOf (k + (hc (tagOf t.1)).i) → ts.size ≠ 0 →
      Eventually (step1 Host.exe) (Done Stp rt S σ m (vblk tp 48 cap') ts t) st1 := fun {Sy st1} hck hm hpc h0 ↦ by
    rw [eg, Bool.and_eq_true] at hck
    have hbl : blks 3 (hc (tagOf t.1)) (gOf (σ0 (tagOf t.1)) (e0.envAt k g m)) = [] := by
      generalize tagOf t.1 = T at hlt
      interval_cases T <;> rfl
    refine loop hp C hS hgr R h51 hoff hnw _ 0 _ st1 rfl (by omega) (fun j _ h ↦ absurd h (Nat.not_lt_zero _))
      (AtO.edge (B := hc (tagOf t.1)) (σs := σ0 (tagOf t.1)) (bl' := fun _ ↦ vblk tp 48 cap') (P' := HeadP ts t tp cap' 0) C hE hm
        hpc hck.1 hck.2 fun σ' H' ↦ by
          have hbl' : blks 3 (hc (tagOf t.1)) (gOf (σ0 (tagOf t.1)) ((e1 (tagOf t.1)).envAt k g m)) = [] := hbl
          rw [hbl']
          refine H'.move .rfl opIn_nil fun d hd ↦ ⟨hL _ ?_, rfl, hnb, rfl, H'.box d fun a ha _ ↦ hd a ha inRegions_nil⟩
          simp only [σ32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have hk := ckE
  simp only [Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, b1'⟩, b2'⟩, c1⟩, c2⟩ := hk
  refine Eventually.mono (p := Done Stp rt S σ m (vblk tp 48 cap') ts t) ?_ fun _ h ↦ h
  clear hsw htag
  generalize hT : tagOf t.1 = T at hlt hE toEnd toHead
  interval_cases T
  · refine At2.walk hp hE (cuts := cuts) (jt := J) wE0 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ toEnd a1 hm hpc ((hemp hc0.1).mpr rfl),
        fun st1 ⟨hm, hc0, hpc⟩ ↦ toHead a2 hm hpc fun e ↦ (nomatch (hemp hc0.1).mp e), trivial⟩
  · refine At2.walk hp hE (cuts := cuts) (jt := J) wE1 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ toEnd b1' hm hpc ((hemp hc0.1).mpr rfl),
        fun st1 ⟨hm, hc0, hpc⟩ ↦ toHead b2' hm hpc fun e ↦ (nomatch (hemp hc0.1).mp e), trivial⟩
  · refine At2.walk hp hE (cuts := cuts) (jt := J) wE2 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ toEnd c1 hm hpc ((hemp hc0.1).mpr rfl),
        fun st1 ⟨hm, hc0, hpc⟩ ↦ toHead c2 hm hpc fun e ↦ (nomatch (hemp hc0.1).mp e), trivial⟩

end

#guard_axioms addTo

end ProverAsm.Bus.X64.LeafFns.Add
