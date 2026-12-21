module

public import Littlewood.HoloTerms
public import Littlewood.EventualDomain

@[expose] public section
namespace LW.Holo

def eventualParams (p N : ℕ) : Params (D p) N where
  q := fun t => t.1.1
  z := fun t => t.1.2.1
  δ := fun t => t.1.2.2.1
  ε := fun t => t.1.2.2.2.1
  s := fun t => eventualSpin t.1

theorem eventual_good (p N : ℕ) : Good (eventualParams p N) (eventualDomain p N) := by
  refine ⟨isOpen_eventualDomain p N, ?_, ?_, ?_, ?_, ?_, fun _ ht => ht.1, fun _ ht => ht.2, ?_⟩
  · simp only [eventualParams]; fun_prop
  · simp only [eventualParams]; fun_prop
  · simp only [eventualParams]; fun_prop
  · simp only [eventualParams]; fun_prop
  · intro i
    by_cases h : i < p <;> simp only [eventualParams,eventualSpin,h,↓reduceDIte] <;> fun_prop
  · intro t ht
    obtain ⟨r,hr,hr',h⟩ := eventualDomain_rate _ ht
    exact ⟨p,r,hr,hr',h.mono (fun _ e i hi j => (e i hi j).1)⟩

end LW.Holo
