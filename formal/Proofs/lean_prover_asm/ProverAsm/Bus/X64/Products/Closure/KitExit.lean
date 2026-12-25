module

public import Elf.X64.Sym.Cfg.At2

/-!
# The closures' kit: a return past a local area of its own

`exitOk` asks RSP at a `ret` leaf to be the frame's region (base ghost 17) plus `fsz + 8`. A function
whose locals are a region of their own (`subq $n, %rsp`, the frame's pushes above them) returns with
RSP a pointer into the locals' region past its end; the cut's alias of that pointer names the frame's
offset. `exitAlOk` is `exitOk` with RSP by such an alias; `At2.exitAl` is `At2.exit` for it.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A `ret` leaf whose RSP `.ptr r o` the leaf's aliases give as the frame's offset `fsz + 8`: to the
return address, the callee-saved registers the caller's, the writes in `lim`. -/
def exitAlOk (fsz : Nat) (A : Cut) (S : SState) (a : Sym) (lim : List (Nat × Nat × Nat)) : Bool :=
  a == .var 16 && (match S.reg .rsp with
    | some (.ptr r o) => match S.aliases.lookup (.ptr r o) with
      | some (r', o') => (A.rs[r']?.map (·.1)) == some 17 && o' == ((fsz + 8 : Nat) : Int)
      | none => false
    | _ => false) &&
  [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => S.reg q == some (.var q.idx)) && writesWithin S lim

end

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- **A `ret` leaf, RSP by an alias**: the contract's return, RSP and `Saved`, and the frame. -/
public theorem At2.exitAl (hA : At2 k m0 fsz Out H A P g st)
    (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data)))
    {lim : List (Nat × Nat × Nat)} (hok : exitAlOk fsz A.toCut S a lim = true) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Saved m0 st'.data ∧
      SameOutside m0.dmem st'.data.dmem
        (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ H g q ∨ Out q ∨ Unm m0 q) := by
  unfold exitAlOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨rfl, hsp⟩, hcs⟩, hlim⟩ := hok
  have hk := hm.kept_ro hA.wf
  refine ⟨hpc.trans (by rw [show (Sym.var 16).eval _ = g 16 from rfl, hA.fixed.ret]; rfl), ?_,
    ⟨fun q hq => ?_, hA.kept.trans hk⟩, (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono fun q h => ?_⟩
  · split at hsp
    · rename_i r o h
      split at hsp
      · rename_i r' o' hl
        simp only [Bool.and_eq_true, beq_iff_eq] at hsp
        obtain ⟨hr, rfl⟩ := hsp
        cases hq : A.rs[r']? with
        | none => rw [Cut2.toCut] at hr; simp only [hq, Option.map_none] at hr; cases hr
        | some q =>
          have hr' : q.1 = 17 := by
            have : (A.rs[r']?.map (·.1)) = some 17 := hr
            rw [hq] at this
            simpa using this
          have hb : (A.envAt k g st.data).base r' = g 17 := by
            show ((A.regions g)[r']?.map (·.1)).getD 0 = _
            rw [Cut.regions_get, hq, ← hr']
            rfl
          rw [show rspOf st'.data = _ from hm.regs .rsp _ h, hm.aliases _ _ _ hl]
          rw [hb, BitVec.ofInt_natCast, BitVec.ofNat_add, ← BitVec.add_assoc, hA.fixed.base]
      · cases hsp
    · cases hsp
  · rw [hm.regs q _ (hcs q (calleeSaved_mem hq))]
    exact hA.fixed.regs q
  · rcases h with (h | h | h | h) | h
    · exact .inl (inLim_append.mpr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl (inLim_append.mpr (.inr h))

end

end NativeRustcX64.Sym.Cfg
