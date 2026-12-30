module

public import ProverX64V3Clmul.Execute.ExecOnce.Call1229
import ProverX64V3Clmul.Execute.ExecOnce.RunWords
import ProverAsm.Heavy

/-!
# The plan's words in the frame at 1229 (x86-64)

`planWords_1229`: the words of the `Plan` at `600`, by the ghosts of the cut at 1216: the index table (ghost 32), the
lists (34, their number 45), the hints' stream numbers (70, their number 66), the program.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- **The words of the `Plan` at `pl`** that the walk reads. -/
structure PlanWords (c : Call) (nc : Nat) (g : Nat → BitVec 64) (pl : BitVec 64) (d : DataMem) : Prop where
  atp : WordAt d (pl + 8#64) 8 (g 32).toNat
  atl : WordAt d (pl + 16#64) 8 nc
  lp : WordAt d (pl + 32#64) 8 (g 34).toNat
  ll : WordAt d (pl + 40#64) 8 (g 45).toNat
  sp : WordAt d (pl + 56#64) 8 (g 70).toNat
  sl : WordAt d (pl + 64#64) 8 (g 66).toNat
  prog : WordAt d (pl + 72#64) 8 c.prog.toNat

end

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {d : MachineData} {nc : Nat}

omit [Host] in
/-- The plan's words among the cut's. -/
private theorem words_mem : (⟨0, 608, 8, .var 32⟩ : Write) ∈ c1216.words ∧ (⟨0, 616, 8, nS⟩ : Write) ∈ c1216.words ∧
    (⟨0, 632, 8, .var 34⟩ : Write) ∈ c1216.words ∧ (⟨0, 640, 8, .var 45⟩ : Write) ∈ c1216.words ∧
    (⟨0, 656, 8, .var 70⟩ : Write) ∈ c1216.words ∧ (⟨0, 664, 8, .var 66⟩ : Write) ∈ c1216.words ∧
    (⟨0, 672, 8, .ptr 2 0⟩ : Write) ∈ c1216.words := by
  decide +kernel

/-- **The plan's words at the call.** -/
theorem planWords_1229 (hA : AtD k c D c1216 P g st) (hd : SegIn c st.data d) (h31 : g 31 = BitVec.ofNat 64 nc)
    (hnc : nc < 2 ^ 64) : PlanWords c nc g (reg d .rsi) d.dmem := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := words_mem
  have hrs : c1216.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  -- A word of the cut at 1216 is in the frame at the call.
  have key : ∀ {o : Nat} {x : Sym}, 112 ≤ o → o + 8 ≤ 2904 → (⟨0, o, 8, x⟩ : Write) ∈ c1216.words →
      WordAt d.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (x.eval (c1216.envAt k g st.data)).toNat := fun h1 h2 hw ↦
    (known_word (more := [(52, 32), (156, 16)]) rfl hA hw).of_agree fun i hi ↦ by
      rw [addr_add]
      exact hd.frame _ (by omega) (by show _ < 2904; omega)
  have at' : ∀ {o v : Nat}, WordAt d.dmem (c.fr.base + BitVec.ofNat 64 (600 + o)) 8 v →
      WordAt d.dmem (c.fr.base + BitVec.ofNat 64 600 + BitVec.ofNat 64 o) 8 v := fun h ↦ by
    rwa [addr_add]
  have hn : (nS.eval (c1216.envAt k g st.data)).toNat = nc := by
    show (g 31).toNat = nc
    rw [h31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc]
  have hp : ((Sym.ptr 2 0).eval (c1216.envAt k g st.data)) = c.prog := by
    have hb : (c1216.envAt k g st.data).base 2 = c.prog := by
      rw [Env.base_eq (show (c1216.envAt k g st.data).regions[2]? = some (g Reg64.rsi.idx, 216) from rfl)]
      exact hA.fixed.regs .rsi
    show (c1216.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
    rw [hb]
    exact BitVec.add_zero _
  rw [hd.rsi]
  refine ⟨at' (o := 8) (key (by decide) (by decide) m1), ?_, at' (o := 32) (key (by decide) (by decide) m3),
    at' (o := 40) (key (by decide) (by decide) m4), at' (o := 56) (key (by decide) (by decide) m5),
    at' (o := 64) (key (by decide) (by decide) m6), ?_⟩
  · have h := key (by decide) (by decide) m2
    rw [hn] at h
    exact at' (o := 16) h
  · have h := key (by decide) (by decide) m7
    rw [hp] at h
    exact at' (o := 72) h

#guard_axioms planWords_1229

end

end ProverX64V3Clmul.Execute.ExecOnce
